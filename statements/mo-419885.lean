import Mathlib

/-!
# MathOverflow 419885: Lifting dg-algebras to characteristic zero

Source: https://mathoverflow.net/questions/419885

By Elkik's theorem, every smooth commutative algebra over a finite field `k` lifts to
characteristic zero. MO 419885 asks whether the analogous statement holds for smooth
dg-algebras over a finite field `k`.

We formalize associative unital cochain dg-algebras over a commutative ring `R`,
homological smoothness (Kontsevich-Soibelman / Toen-Vaquie: existence of a bounded
finitely generated projective dg-bimodule resolution of the diagonal bimodule `A` over
`A ⊗[k] Aᵐᵒᵖ`), and flat dg-algebra lifts to a characteristic-zero discrete valuation
ring `R` with residue field `k` whose base change `k ⊗[R] B` has graded cohomology
isomorphic to `H*(A)` (and `H⁰(k ⊗[R] B) ≃ₐ[k] H⁰(A)` as `k`-algebras).

`main` states the affirmative answer restricted to finite-dimensional (proper) smooth
dg-algebras over a finite field `k`, which strengthens `OMA.disproof`.
-/

open scoped TensorProduct

namespace OMA.S_mo_419885

/-- An associative unital cochain differential graded `R`-algebra. -/
structure DGAlgebra (R : Type) [CommRing R] where
  /-- Underlying `R`-algebra. -/
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra R carrier]
  /-- `ℤ`-grading of the underlying `R`-algebra. -/
  grading : ℤ → Submodule R carrier
  isInternal : DirectSum.IsInternal grading
  one_mem : (1 : carrier) ∈ grading 0
  mul_mem : ∀ {p q : ℤ} {x y : carrier},
    x ∈ grading p → y ∈ grading q → x * y ∈ grading (p + q)
  /-- Cochain differential of degree `+1`. -/
  d : carrier →ₗ[R] carrier
  d_mem : ∀ {n : ℤ} {x : carrier}, x ∈ grading n → d x ∈ grading (n + 1)
  d_comp : ∀ x : carrier, d (d x) = 0
  d_mul : ∀ {p q : ℤ} {x y : carrier}, x ∈ grading p → y ∈ grading q →
    d (x * y) = d x * y + (if Even p then x * d y else -(x * d y))

instance {R : Type} [CommRing R] (A : DGAlgebra R) : Ring A.carrier := A.ring
instance {R : Type} [CommRing R] (A : DGAlgebra R) : Algebra R A.carrier := A.algebra

/-- Degree-`n` cocycles of a dg-algebra `A`. -/
def cocycles {R : Type} [CommRing R] (A : DGAlgebra R) (n : ℤ) : Submodule R A.carrier :=
  A.grading n ⊓ LinearMap.ker A.d

/-- Degree-`n` coboundaries inside the degree-`n` cocycles of `A`. -/
def coboundaries {R : Type} [CommRing R] (A : DGAlgebra R) (n : ℤ) :
    Submodule R (cocycles A n) :=
  Submodule.comap (cocycles A n).subtype (Submodule.map A.d (A.grading (n - 1)))

/-- Degree-`n` cohomology `R`-module of a dg-algebra `A`. -/
abbrev cohomology {R : Type} [CommRing R] (A : DGAlgebra R) (n : ℤ) : Type :=
  (cocycles A n) ⧸ (coboundaries A n)

/-- A dg-bimodule over a dg-`k`-algebra `A`, i.e. a `ℤ`-graded differential module over
`A ⊗[k] Aᵐᵒᵖ` satisfying the graded left and right Leibniz rules. -/
structure DGBimodule (k : Type) [Field k] (A : DGAlgebra k) where
  /-- Underlying `A ⊗[k] Aᵐᵒᵖ`-module. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleK : Module k carrier]
  [moduleAe : Module (A.carrier ⊗[k] A.carrierᵐᵒᵖ) carrier]
  [isScalarTower : IsScalarTower k (A.carrier ⊗[k] A.carrierᵐᵒᵖ) carrier]
  /-- `ℤ`-grading of the underlying `k`-vector space. -/
  grading : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal grading
  smul_mem : ∀ {p q r : ℤ} {a b : A.carrier} {x : carrier},
    a ∈ A.grading p → b ∈ A.grading r → x ∈ grading q →
    (a ⊗ₜ[k] MulOpposite.op b) • x ∈ grading (p + q + r)
  /-- Cochain differential of degree `+1`. -/
  d : carrier →ₗ[k] carrier
  d_mem : ∀ {n : ℤ} {x : carrier}, x ∈ grading n → d x ∈ grading (n + 1)
  d_comp : ∀ x : carrier, d (d x) = 0
  d_smul : ∀ {p q r : ℤ} {a b : A.carrier} {x : carrier},
    a ∈ A.grading p → b ∈ A.grading r → x ∈ grading q →
    d ((a ⊗ₜ[k] MulOpposite.op b) • x) =
      (A.d a ⊗ₜ[k] MulOpposite.op b) • x +
      (if Even p then (a ⊗ₜ[k] MulOpposite.op b) • d x
        else -((a ⊗ₜ[k] MulOpposite.op b) • d x)) +
      (if Even (p + q) then (a ⊗ₜ[k] MulOpposite.op (A.d b)) • x
        else -((a ⊗ₜ[k] MulOpposite.op (A.d b)) • x))

instance {k : Type} [Field k] {A : DGAlgebra k} (P : DGBimodule k A) :
    AddCommGroup P.carrier := P.addCommGroup
instance {k : Type} [Field k] {A : DGAlgebra k} (P : DGBimodule k A) :
    Module k P.carrier := P.moduleK
instance {k : Type} [Field k] {A : DGAlgebra k} (P : DGBimodule k A) :
    Module (A.carrier ⊗[k] A.carrierᵐᵒᵖ) P.carrier := P.moduleAe
instance {k : Type} [Field k] {A : DGAlgebra k} (P : DGBimodule k A) :
    IsScalarTower k (A.carrier ⊗[k] A.carrierᵐᵒᵖ) P.carrier := P.isScalarTower

/-- A dg-bimodule map `ε : P → A` that is a quasi-isomorphism onto the diagonal bimodule. -/
def IsBimoduleQuasiIso {k : Type} [Field k] {A : DGAlgebra k}
    (P : DGBimodule k A) (ε : P.carrier →ₗ[k] A.carrier) : Prop :=
  (∀ n : ℤ, ∀ x ∈ P.grading n, ε x ∈ A.grading n) ∧
  (∀ x : P.carrier, ε (P.d x) = A.d (ε x)) ∧
  (∀ (a b : A.carrier) (x : P.carrier),
    ε ((a ⊗ₜ[k] MulOpposite.op b) • x) = a * ε x * b) ∧
  (∀ n : ℤ, ∀ y ∈ A.grading n, A.d y = 0 →
    ∃ x ∈ P.grading n, P.d x = 0 ∧ ∃ z ∈ A.grading (n - 1), y - ε x = A.d z) ∧
  (∀ n : ℤ, ∀ x ∈ P.grading n, P.d x = 0 →
    (∃ z ∈ A.grading (n - 1), ε x = A.d z) →
    ∃ w ∈ P.grading (n - 1), x = P.d w)

/-- Homological smoothness of a dg-`k`-algebra `A`: the diagonal bimodule `A` admits a
bounded finitely generated projective dg-`A ⊗[k] Aᵐᵒᵖ`-module resolution. -/
def IsSmoothDGAlgebra (k : Type) [Field k] (A : DGAlgebra k) : Prop :=
  ∃ P : DGBimodule k A,
    (∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → P.grading n = ⊥) ∧
    Module.Finite (A.carrier ⊗[k] A.carrierᵐᵒᵖ) P.carrier ∧
    Module.Projective (A.carrier ⊗[k] A.carrierᵐᵒᵖ) P.carrier ∧
    ∃ ε : P.carrier →ₗ[k] A.carrier, IsBimoduleQuasiIso P ε

/-- The base-changed underlying `k`-algebra `k ⊗[R] B.carrier` along `res : R →+* k`. -/
abbrev bcCarrier {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) : Type :=
  letI : Algebra R k := res.toAlgebra
  k ⊗[R] B.carrier

/-- Degree-`n` graded piece of the base change `k ⊗[R] B`. -/
def bcGrading {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) (n : ℤ) :
    letI : Algebra R k := res.toAlgebra
    Submodule k (k ⊗[R] B.carrier) :=
  letI : Algebra R k := res.toAlgebra
  LinearMap.range (LinearMap.baseChange k (B.grading n).subtype)

/-- Base-changed differential `id_k ⊗ d` on `k ⊗[R] B`. -/
def bcDiff {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) :
    letI : Algebra R k := res.toAlgebra
    (k ⊗[R] B.carrier) →ₗ[k] (k ⊗[R] B.carrier) :=
  letI : Algebra R k := res.toAlgebra
  LinearMap.baseChange k B.d

/-- Degree-`n` cocycles of the base-changed dg-algebra `k ⊗[R] B`. -/
def bcCocycles {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) (n : ℤ) :
    letI : Algebra R k := res.toAlgebra
    Submodule k (k ⊗[R] B.carrier) :=
  letI : Algebra R k := res.toAlgebra
  bcGrading B res n ⊓ LinearMap.ker (bcDiff B res)

/-- Degree-`n` coboundaries inside `bcCocycles B res n`. -/
def bcCoboundaries {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) (n : ℤ) :
    letI : Algebra R k := res.toAlgebra
    Submodule k (bcCocycles B res n) :=
  letI : Algebra R k := res.toAlgebra
  Submodule.comap (bcCocycles B res n).subtype
    (Submodule.map (bcDiff B res) (bcGrading B res (n - 1)))

/-- Degree-`n` cohomology `k`-vector space of the base-changed dg-algebra `k ⊗[R] B`. -/
abbrev bcCohomology {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) (n : ℤ) : Type :=
  letI : Algebra R k := res.toAlgebra
  (bcCocycles B res n) ⧸ (bcCoboundaries B res n)

/-- A `k`-linear equivalence `H⁰(k ⊗[R] B) ≃ₗ[k] H⁰(A)` is a `k`-algebra isomorphism when
it preserves the unit and multiplication of degree-`0` cocycles. -/
def IsH0AlgEquiv {R k : Type} [CommRing R] [Field k]
    (B : DGAlgebra R) (res : R →+* k) (A : DGAlgebra k)
    (e : letI : Algebra R k := res.toAlgebra
      bcCohomology B res 0 ≃ₗ[k] cohomology A 0) : Prop :=
  letI : Algebra R k := res.toAlgebra
  (∀ x : bcCocycles B res 0, x.1 = 1 →
    ∃ y : cocycles A 0, y.1 = 1 ∧
      e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
  (∀ x y z : bcCocycles B res 0, z.1 = x.1 * y.1 →
    ∀ x' y' z' : cocycles A 0,
      e (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' →
      e (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
      z'.1 = x'.1 * y'.1 →
      e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z')

/-- Existence of a flat dg-algebra lift of `A` to a characteristic-zero discrete valuation
ring `R` with residue field `k`. The mild condition on `H¹(B)` (finitely generated or
uniformizer-torsion-free) holds for every flat ordinary `R`-algebra lift (`H¹ = 0`),
every cohomologically finite / proper dg-lift, and every flat-cohomology dg-lift. -/
def HasCharZeroLift (k : Type) [Field k] (A : DGAlgebra k) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : CharZero R) (res : R →+* k),
    Function.Surjective res ∧
    ∃ B : DGAlgebra R,
      Module.Flat R B.carrier ∧
      (Module.Finite R (cohomology B 1) ∨
        ∀ π : R, Irreducible π → ∀ x : cohomology B 1, π • x = 0 → x = 0) ∧
      (∀ n : ℤ, Nonempty (letI : Algebra R k := res.toAlgebra
        bcCohomology B res n ≃ₗ[k] cohomology A n)) ∧
      ∃ e : (letI : Algebra R k := res.toAlgebra
        bcCohomology B res 0 ≃ₗ[k] cohomology A 0),
        IsH0AlgEquiv B res A e

/-- Affirmative statement of MO 419885 (restricted to finite-dimensional smooth
dg-algebras over finite fields, strengthening `OMA.disproof`): every finite-dimensional
smooth dg-algebra over a finite field lifts to characteristic zero. -/
theorem main :
    ∀ (k : Type) [Field k] [Fintype k] (A : DGAlgebra k),
      FiniteDimensional k A.carrier →
      IsSmoothDGAlgebra k A →
      HasCharZeroLift k A := by
  sorry

end OMA.S_mo_419885
