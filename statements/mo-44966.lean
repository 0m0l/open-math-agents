import Mathlib

/-!
# Closed orbits and reductive groups

Source: https://mathoverflow.net/questions/44966

Let a reductive algebraic group `G` over a perfect field `k` act on an affine
`k`-variety `X`. Let `x` be a `k`-point of `X`. If the orbit of `x` is
Zariski closed, then its stabilizer is reductive. The question gives the
algebraically closed case and asks whether the result extends to perfect
fields. That given case is the premise of the extension theorem.

As in the comments, `G` is connected and the stabilizer may be disconnected.
The orbit and stabilizer are taken in the sense of algebraic varieties:
closedness is tested on the geometric orbit and reductivity means trivial
geometric connected unipotent radical. In particular the stabilizer here
is the reduced algebraic stabilizer. The group is presented as a closed
subgroup of a general linear group and the action is given by polynomials
in the affine coordinates, including the inverse determinant coordinate.
-/

namespace OMA.S_mo_44966

universe u

abbrev MatrixGroup (n : ℕ) (K : Type u) [Field K] := Matrix.GeneralLinearGroup (Fin n) K

abbrev GroupCoord (n : ℕ) := (Fin n × Fin n) ⊕ Unit

noncomputable def coordinates {n : ℕ} {K : Type u} [Field K] (g : MatrixGroup n K) : GroupCoord n → K :=
  Sum.elim (fun ij => (g : Matrix (Fin n) (Fin n) K) ij.1 ij.2)
    (fun _ => ((g⁻¹ : MatrixGroup n K) : Matrix (Fin n) (Fin n) K).det)

def zeros {k K : Type u} [Field k] [Field K] {ι A : Type*}
    (f : k →+* K) (coord : A → ι → K) (equations : Set (MvPolynomial ι k)) : Set A :=
  {a | ∀ p ∈ equations, p.eval₂ f (coord a) = 0}

def zariskiClosed {K : Type u} [Field K] {ι A : Type*}
    (coord : A → ι → K) (s : Set A) : Prop :=
  ∃ equations, s = zeros (RingHom.id K) coord equations

def groupZariski (n : ℕ) (K : Type u) [Field K] : TopologicalSpace (MatrixGroup n K) :=
  TopologicalSpace.generateFrom {s | zariskiClosed coordinates sᶜ}

def connected {n : ℕ} {K : Type u} [Field K] (s : Set (MatrixGroup n K)) : Prop :=
  @IsConnected _ (groupZariski n K) s

/-- Trivial connected unipotent radical, allowing a disconnected group. -/
def reductive {n : ℕ} {K : Type u} [Field K] (G : Set (MatrixGroup n K)) : Prop :=
  ∀ N : Subgroup (MatrixGroup n K), (N : Set (MatrixGroup n K)) ⊆ G →
    (∀ g ∈ G, ∀ h ∈ N, g * h * g⁻¹ ∈ N) →
    zariskiClosed coordinates (N : Set (MatrixGroup n K)) → connected (N : Set (MatrixGroup n K)) →
    (∀ h ∈ N, IsNilpotent ((h : Matrix (Fin n) (Fin n) K) - 1)) → N = ⊥

structure Presentation (k : Type u) [Field k] (n d : ℕ) where
  groupEquations : Set (MvPolynomial (GroupCoord n) k)
  varietyEquations : Set (MvPolynomial (Fin d) k)
  action : Fin d → MvPolynomial (GroupCoord n ⊕ Fin d) k

namespace Presentation

variable {k K : Type u} [Field k] [Field K] {n d : ℕ}

def groupPoints (P : Presentation k n d) (f : k →+* K) : Set (MatrixGroup n K) :=
  zeros f coordinates P.groupEquations

def varietyPoints (P : Presentation k n d) (f : k →+* K) : Set (Fin d → K) :=
  zeros f id P.varietyEquations

noncomputable def act (P : Presentation k n d) (f : k →+* K) (g : MatrixGroup n K) (x : Fin d → K) :
    Fin d → K :=
  fun i => (P.action i).eval₂ f (Sum.elim (coordinates g) x)

structure IsAction (P : Presentation k n d) (f : k →+* K) : Prop where
  one_mem : 1 ∈ P.groupPoints f
  mul_mem : ∀ g ∈ P.groupPoints f, ∀ h ∈ P.groupPoints f, g * h ∈ P.groupPoints f
  inv_mem : ∀ g ∈ P.groupPoints f, g⁻¹ ∈ P.groupPoints f
  act_mem : ∀ g ∈ P.groupPoints f, ∀ y ∈ P.varietyPoints f, P.act f g y ∈ P.varietyPoints f
  one_act : ∀ y ∈ P.varietyPoints f, P.act f 1 y = y
  mul_act : ∀ g ∈ P.groupPoints f, ∀ h ∈ P.groupPoints f, ∀ y ∈ P.varietyPoints f,
    P.act f (g * h) y = P.act f g (P.act f h y)

def orbit (P : Presentation k n d) (f : k →+* K) (x : Fin d → K) : Set (Fin d → K) :=
  {y | ∃ g ∈ P.groupPoints f, P.act f g x = y}

def stabilizer (P : Presentation k n d) (f : k →+* K) (x : Fin d → K) : Set (MatrixGroup n K) :=
  {g ∈ P.groupPoints f | P.act f g x = x}

noncomputable def baseChange (P : Presentation k n d) (f : k →+* K) : Presentation K n d where
  groupEquations := MvPolynomial.map f '' P.groupEquations
  varietyEquations := MvPolynomial.map f '' P.varietyEquations
  action i := MvPolynomial.map f (P.action i)

end Presentation

/-- The result over algebraically closed fields supplied in the question. -/
def AlgebraicallyClosedCase : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (n d : ℕ) (P : Presentation K n d),
    let f := RingHom.id K
    P.IsAction f → connected (P.groupPoints f) → reductive (P.groupPoints f) →
      ∀ x ∈ P.varietyPoints f, zariskiClosed id (P.orbit f x) →
        reductive (P.stabilizer f x)

theorem main : AlgebraicallyClosedCase.{u} →
    ∀ (k : Type u) [Field k] [PerfectField k] (n d : ℕ) (P : Presentation k n d),
      let f := algebraMap k (AlgebraicClosure k)
      P.IsAction f → connected (P.groupPoints f) → reductive (P.groupPoints f) →
        ∀ x ∈ P.varietyPoints (RingHom.id k),
          zariskiClosed id (P.orbit f (f ∘ x)) → reductive (P.stabilizer f (f ∘ x)) := by
  sorry

end OMA.S_mo_44966
