import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 130141: Binary Operation on a Cubic Surface

Posed by Will Sawin (May 9, 2013): on a smooth cubic surface in `ℙ³`, define a partial binary
operation sending a pair of distinct points `x, y` (whose joining line is not contained in the
surface) to the third point of intersection of the line `xy` with the surface. Is there a
non-vacuous word identity in `4` variables for this operation that is not implied in equational
logic by the non-vacuous word identities in at most `3` variables?
-/

namespace OMA.S_mo_130141

/-- Formal terms in a single binary operation symbol over a variable alphabet `α`. -/
inductive Term (α : Type) : Type
  | var : α → Term α
  | op : Term α → Term α → Term α

/-- Simultaneous substitution of terms for variables in a binary term. -/
def Term.subst {α β : Type} : Term α → (α → Term β) → Term β
  | .var a, σ => σ a
  | .op u v, σ => .op (u.subst σ) (v.subst σ)

/-- An indexed family of formal binary identities `u ≈ v` of finite arity. -/
def AxiomSet : Type := ∀ r : ℕ, Term (Fin r) → Term (Fin r) → Prop

/-- Birkhoff equational derivability from an axiom set `E`, allowing arbitrary intermediate
variables in `ℕ`. -/
inductive EquationalClosure (E : AxiomSet) : Term ℕ → Term ℕ → Prop
  | refl (t : Term ℕ) : EquationalClosure E t t
  | symm {s t : Term ℕ} : EquationalClosure E s t → EquationalClosure E t s
  | trans {s t u : Term ℕ} :
      EquationalClosure E s t → EquationalClosure E t u → EquationalClosure E s u
  | congr {s₁ s₂ t₁ t₂ : Term ℕ} :
      EquationalClosure E s₁ s₂ → EquationalClosure E t₁ t₂ →
      EquationalClosure E (.op s₁ t₁) (.op s₂ t₂)
  | subst {r : ℕ} {u v : Term (Fin r)} (σ : Fin r → Term ℕ) :
      E r u v → EquationalClosure E (u.subst σ) (v.subst σ)

/-- Projective equality of homogeneous coordinate vectors in `K⁴`: `y = c • x` for some `c ≠ 0`. -/
def ProjEq {K : Type*} [Field K] (x y : Fin 4 → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ y = c • x

/-- A nonzero vector `x ∈ K⁴` represents a point of the hypersurface `F = 0` in `ℙ³_K`. -/
def OnCubic {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K) (x : Fin 4 → K) : Prop :=
  x ≠ 0 ∧ MvPolynomial.eval x F = 0

/-- `F` cuts out a smooth cubic surface in `ℙ³_K`: `F` is a nonzero homogeneous polynomial of
degree `3` with no nonzero singular point over any field extension of `K`. -/
def IsSmoothCubicSurface {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 3 ∧
    ∀ (L : Type) [Field L] [Algebra K L] (x : Fin 4 → L),
      x ≠ 0 → MvPolynomial.aeval x F = 0 →
      ∃ i : Fin 4, MvPolynomial.aeval x (MvPolynomial.pderiv i F) ≠ 0

/-- Coefficient of `T ^ k` in `F(x + T y) ∈ K[T]`. -/
noncomputable def polarCoeff {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K)
    (x y : Fin 4 → K) (k : ℕ) : K :=
  (MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) F).coeff k

/-- Partial secant operation on a cubic surface `F = 0` in `ℙ³_K`: for projectively distinct points
`x, y` on `F = 0` whose joining line is not contained in `F = 0`, returns homogeneous coordinates
`c₂ • x - c₁ • y` of the third point of intersection (counted with multiplicity) of the line `xy`
with `F = 0`, where `F(x + T y) = c₁ T + c₂ T²`; otherwise returns `none`. -/
noncomputable def secantPoint {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K)
    (x y : Fin 4 → K) : Option (Fin 4 → K) :=
  @ite _ (ProjEq x y ∨ polarCoeff F x y 1 = 0 ∧ polarCoeff F x y 2 = 0)
    (Classical.propDecidable _) none
    (some (polarCoeff F x y 2 • x - polarCoeff F x y 1 • y))

/-- Recursive partial evaluation of a binary term on a tuple of points of a cubic surface. -/
noncomputable def evalTerm {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K)
    {r : ℕ} (pts : Fin r → Fin 4 → K) : Term (Fin r) → Option (Fin 4 → K)
  | .var i => some (pts i)
  | .op u v =>
      match evalTerm F pts u, evalTerm F pts v with
      | some x, some y => secantPoint F x y
      | _, _ => none

/-- A pair of `r`-variable binary terms `w₁, w₂` is a non-vacuous word identity of the cubic-surface
binary operation if `w₁` and `w₂` agree projectively whenever both are defined on a smooth cubic
surface in `ℙ³` over a field, and both are simultaneously defined at some tuple of points on some
smooth cubic surface in `ℙ³`. -/
def IsCubicSurfaceIdentity {r : ℕ} (w₁ w₂ : Term (Fin r)) : Prop :=
  (∀ (K : Type) [Field K] (F : MvPolynomial (Fin 4) K), IsSmoothCubicSurface F →
    ∀ pts : Fin r → Fin 4 → K, (∀ i, OnCubic F (pts i)) →
    ∀ q₁ q₂ : Fin 4 → K, evalTerm F pts w₁ = some q₁ → evalTerm F pts w₂ = some q₂ →
      ProjEq q₁ q₂) ∧
  (∃ (K : Type) (_ : Field K) (F : MvPolynomial (Fin 4) K) (pts : Fin r → Fin 4 → K),
    IsSmoothCubicSurface F ∧ (∀ i, OnCubic F (pts i)) ∧
    (∃ q₁, evalTerm F pts w₁ = some q₁) ∧ (∃ q₂, evalTerm F pts w₂ = some q₂))

/-- The axiom set consisting of all non-vacuous cubic-surface word identities in at most `3`
variables. -/
def ThreeVarIdentities : AxiomSet :=
  fun r w₁ w₂ => r ≤ 3 ∧ IsCubicSurfaceIdentity w₁ w₂

/-- There exists a non-vacuous `4`-variable word identity of the binary operation on smooth cubic
surfaces that is not derivable in equational logic from all non-vacuous word identities in at most
`3` variables. -/
theorem main :
    ∃ w₁ w₂ : Term (Fin 4),
      IsCubicSurfaceIdentity w₁ w₂ ∧
      ¬ EquationalClosure ThreeVarIdentities
          (w₁.subst fun i => .var i.val) (w₂.subst fun i => .var i.val) := by
  sorry

end OMA.S_mo_130141
