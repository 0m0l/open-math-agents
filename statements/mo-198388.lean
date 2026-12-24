/-
MathOverflow 198388:
"Intersections of the B-orbits and the orbits of some other Borel subgroups
in the flag variety G/B"
https://mathoverflow.net/questions/198388

Let G = SL_n(ℂ), B be the standard Borel subgroup (upper triangular matrices),
and w B w⁻¹ be the conjugate Borel subgroup for w in the Weyl group S_n
(represented by any monomial lift g ∈ SL_n(ℂ) of w). In the flag variety G/B,
are all intersections of a B-orbit and a w B w⁻¹-orbit affine? Are they all
equidimensional?

We formalize both binary questions:
1. Every intersection of a B-orbit and a w B w⁻¹-orbit in SL_n(ℂ)/B is affine
   (isomorphic as an algebraic variety to a Zariski-closed subset of ℂ^m).
2. Such intersections are NOT in general equidimensional (in SL_5(ℂ)/B, an
   intersection can have irreducible components of different Krull dimensions).
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.KrullDimension

namespace OMA.S_mo_198388

/-- The special linear group `SL_n(ℂ)`. -/
abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℂ

/-- The standard Borel subgroup `B ⊆ SL_n(ℂ)` of upper triangular matrices. -/
noncomputable def borelSubgroup (n : ℕ) : Subgroup (SL n) where
  carrier := {g | ∀ i j : Fin n, j < i → g.1 i j = 0}
  mul_mem' {_ _} ha hb := Matrix.BlockTriangular.mul ha hb
  one_mem' := Matrix.blockTriangular_one
  inv_mem' {a} ha :=
    let _ : Invertible a.1 :=
      { invOf := a.1.adjugate
        invOf_mul_self := (a.1.adjugate_mul).trans (a.2.symm ▸ one_smul ℂ (1 : Matrix _ _ ℂ))
        mul_invOf_self := (a.1.mul_adjugate).trans (a.2.symm ▸ one_smul ℂ (1 : Matrix _ _ ℂ)) }
    let h_eq : a.1⁻¹ = a.1.adjugate :=
      Matrix.inv_eq_right_inv
        ((a.1.mul_adjugate).trans (a.2.symm ▸ one_smul ℂ (1 : Matrix _ _ ℂ)))
    let h_inv : Matrix.BlockTriangular a.1.adjugate id :=
      h_eq ▸ Matrix.blockTriangular_inv_of_blockTriangular ha
    fun _ _ hij => h_inv hij

/-- The complete flag variety `SL_n(ℂ) / B` as left cosets of `B`. -/
abbrev Flag (n : ℕ) := SL n ⧸ borelSubgroup n

/-- A monomial lift `g ∈ SL_n(ℂ)` representing a Weyl group element `w ∈ S_n`. -/
def isWeylLift {n : ℕ} (w : Equiv.Perm (Fin n)) (g : SL n) : Prop :=
  ∃ d : Fin n → ℂ, ∀ i j : Fin n, g.1 i j = if i = w j then d j else 0

/-- The `B`-orbit of a flag `x ∈ SL_n(ℂ) / B`. -/
def borelOrbit {n : ℕ} (x : Flag n) : Set (Flag n) :=
  {z | ∃ b ∈ borelSubgroup n, b • x = z}

/-- The `(g B g⁻¹)`-orbit of a flag `y ∈ SL_n(ℂ) / B`. -/
def conjBorelOrbit {n : ℕ} (g : SL n) (y : Flag n) : Set (Flag n) :=
  {z | ∃ b ∈ borelSubgroup n, (g * b * g⁻¹) • y = z}

/-- The prime (maximal) ideal of polynomials in `ℂ[ι]` vanishing at `x : ι → ℂ`. -/
noncomputable def evalPrime {ι : Type*} (x : ι → ℂ) : PrimeSpectrum (MvPolynomial ι ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime (MvPolynomial.eval x)⟩

/-- The classical Zariski topology on affine space `ι → ℂ`, pulled back from `PrimeSpectrum`. -/
noncomputable abbrev affineZariski (ι : Type*) : TopologicalSpace (ι → ℂ) :=
  TopologicalSpace.induced evalPrime inferInstance

/-- The Zariski topology on `SL_n(ℂ)` induced from matrix space `ℂ^(n × n)`. -/
noncomputable abbrev slZariski (n : ℕ) : TopologicalSpace (SL n) :=
  TopologicalSpace.induced (fun g : SL n => Function.uncurry g.1)
    (affineZariski (Fin n × Fin n))

/-- The quotient Zariski topology on the flag variety `SL_n(ℂ) / B`. -/
noncomputable abbrev flagZariski (n : ℕ) : TopologicalSpace (Flag n) :=
  TopologicalSpace.coinduced (QuotientGroup.mk : SL n → Flag n) (slZariski n)

/-- A function `f : (ι → ℂ) → ℂ` is regular on `S ⊆ ℂ^ι` if it is locally a ratio of polynomials
with nonvanishing denominator on `S`. -/
def IsRegularOnAffine {ι : Type*} (S : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ x ∈ S, ∃ p q : MvPolynomial ι ℂ,
    MvPolynomial.eval x q ≠ 0 ∧
    ∀ y ∈ S, MvPolynomial.eval y q ≠ 0 → f y * MvPolynomial.eval y q = MvPolynomial.eval y p

/-- A function `f : SL_n(ℂ)/B → ℂ` is regular on `X` if its pullback to `π⁻¹(X) ⊆ SL_n(ℂ)`
is locally a ratio of polynomials in the matrix entries with nonvanishing denominator. -/
def IsRegularOnFlag {n : ℕ} (X : Set (Flag n)) (f : Flag n → ℂ) : Prop :=
  ∀ g : SL n, (QuotientGroup.mk g : Flag n) ∈ X →
    ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
      MvPolynomial.eval (Function.uncurry g.1) q ≠ 0 ∧
      ∀ h : SL n, (QuotientGroup.mk h : Flag n) ∈ X →
        MvPolynomial.eval (Function.uncurry h.1) q ≠ 0 →
        f (QuotientGroup.mk h) * MvPolynomial.eval (Function.uncurry h.1) q =
          MvPolynomial.eval (Function.uncurry h.1) p

/-- A subset `X ⊆ SL_n(ℂ)/B` is an affine algebraic variety if it is isomorphic (as a ringed space
with Zariski topology and sheaf of regular functions) to a Zariski-closed subset `V ⊆ ℂ^m`. -/
def IsAffine {n : ℕ} (X : Set (Flag n)) : Prop :=
  ∃ (m : ℕ) (V : Set (Fin m → ℂ)),
    @IsClosed (Fin m → ℂ) (affineZariski (Fin m)) V ∧
    ∃ (φ : Flag n → Fin m → ℂ) (ψ : (Fin m → ℂ) → Flag n),
      (∀ x ∈ X, φ x ∈ V ∧ ψ (φ x) = x) ∧
      (∀ y ∈ V, ψ y ∈ X ∧ φ (ψ y) = y) ∧
      @ContinuousOn (Flag n) (Fin m → ℂ) (flagZariski n) (affineZariski (Fin m)) φ X ∧
      @ContinuousOn (Fin m → ℂ) (Flag n) (affineZariski (Fin m)) (flagZariski n) ψ V ∧
      (∀ W ⊆ V, ∀ h : (Fin m → ℂ) → ℂ,
        IsRegularOnAffine W h → IsRegularOnFlag (X ∩ φ ⁻¹' W) (h ∘ φ)) ∧
      (∀ U ⊆ X, ∀ f : Flag n → ℂ,
        IsRegularOnFlag U f → IsRegularOnAffine (V ∩ ψ ⁻¹' U) (f ∘ ψ))

/-- A subset `X ⊆ SL_n(ℂ)/B` is equidimensional if all of its Zariski-irreducible components
have the same topological Krull dimension. -/
def IsEquidimensional {n : ℕ} (X : Set (Flag n)) : Prop :=
  let tX : TopologicalSpace X := (flagZariski n).induced Subtype.val
  ∀ C₁ ∈ @irreducibleComponents X tX, ∀ C₂ ∈ @irreducibleComponents X tX,
    @topologicalKrullDim C₁ (tX.induced Subtype.val) =
      @topologicalKrullDim C₂ (tX.induced Subtype.val)

/-- In the flag variety `SL_n(ℂ) / B`, every intersection of a `B`-orbit and a `w B w⁻¹`-orbit
(`w ∈ S_n`) is affine, whereas such intersections are not in general equidimensional. -/
theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ (w : Equiv.Perm (Fin n)) (g : SL n), isWeylLift w g →
      ∀ x y : Flag n, IsAffine (borelOrbit x ∩ conjBorelOrbit g y)) ∧
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (w : Equiv.Perm (Fin n)) (g : SL n), isWeylLift w g →
      ∀ x y : Flag n, IsEquidimensional (borelOrbit x ∩ conjBorelOrbit g y)) := by
  sorry

end OMA.S_mo_198388
