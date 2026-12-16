import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Enriques Involution on the Kummer K3 Surface of `ℂ² / (ℤ + iℤ)²`

Let `Λ = ℤ + iℤ ⊂ ℂ` and let `A = ℂ² / Λ²` be the product abelian surface.
The minimal resolution of the Kummer quotient `A / ⟨±1⟩` is the Kummer K3 surface
`Km(A) = Bl_{A[2]}(A) / ⟨±1⟩`, whose underlying space decomposes as the smooth locus
`(A \ A[2]) / ⟨±1⟩` together with the 16 exceptional `ℙ¹(ℂ)`-divisors `ℙ(T_p A)`
over the 2-torsion locus `A[2]`.

We formalize that there exists a holomorphic affine automorphism `φ(z) = L(z) + t`
of `A = ℂ² / Λ²` commuting with `±1` whose induced map on `Km(A)` is a fixed-point-free
involution acting anti-symplectically (`det_ℂ L = -1`) on the canonical holomorphic
2-form `dz₁ ∧ dz₂`, so that the quotient `Km(A) / ⟨φ̃⟩` is an Enriques surface.
-/

namespace OMA.S_mo_119582

/-- The Gaussian integer lattice `Λ = ℤ + iℤ` as an additive subgroup of `ℂ`. -/
def gaussianLattice : AddSubgroup ℂ :=
  AddSubgroup.closure {(1 : ℂ), Complex.I}

/-- The product lattice `Λ² = Λ × Λ` inside `ℂ²`. -/
def abelianLattice : AddSubgroup (ℂ × ℂ) :=
  gaussianLattice.prod gaussianLattice

/-- The complex abelian surface `A = ℂ² / Λ²`. -/
abbrev AbelianSurface : Type :=
  (ℂ × ℂ) ⧸ abelianLattice

/-- The 2-torsion singular locus `A[2] = {p ∈ A | p = -p}` of the Kummer involution. -/
def kummerSingular : Set AbelianSurface :=
  {p | p = -p}

/-- The `⟨±1⟩`-equivalence relation on the smooth locus `A \ A[2]`. -/
def kummerSmoothSetoid : Setoid {p : AbelianSurface // p ∉ kummerSingular} where
  r x y := x.1 = y.1 ∨ x.1 = -y.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (neg_eq_iff_eq_neg.mp h.symm))
      trans := by
        intro x y z hxy hyz
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (hxy.trans hyz)
        · exact Or.inr (hxy.trans hyz)
        · exact Or.inr (hxy.trans (congrArg Neg.neg hyz))
        · exact Or.inl (hxy.trans ((congrArg Neg.neg hyz).trans (neg_neg z.1))) }

/-- The minimal resolution `Km(A) = Bl_{A[2]}(A) / ⟨±1⟩` of the Kummer quotient `A / ⟨±1⟩`:
the smooth quotient `(A \ A[2]) / ⟨±1⟩` together with the exceptional `ℙ¹(ℂ)`-divisors
`ℙ(T_p A) = ℙ(ℂ²)` over each 2-torsion point `p ∈ A[2]`. -/
abbrev KummerSurface : Type :=
  Quotient kummerSmoothSetoid ⊕
    ({p : AbelianSurface // p ∈ kummerSingular} × Projectivization ℂ (ℂ × ℂ))

/-- A holomorphic affine automorphism `z ↦ L(z) + t` of the complex torus `A = ℂ² / Λ²`. -/
structure AffineAutA where
  linear : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)
  preserves_lattice : ∀ v : ℂ × ℂ, v ∈ abelianLattice ↔ linear v ∈ abelianLattice
  trans : ℂ × ℂ

/-- The induced map `A → A` of a holomorphic affine automorphism of `A = ℂ² / Λ²`. -/
def AffineAutA.toFun (φ : AffineAutA) (p : AbelianSurface) : AbelianSurface :=
  Quotient.liftOn' p
    (fun z ↦ (QuotientAddGroup.mk (φ.linear z + φ.trans) : AbelianSurface))
    (by
      intro z₁ z₂ h
      change (QuotientAddGroup.mk (φ.linear z₁ + φ.trans) : AbelianSurface) =
        QuotientAddGroup.mk (φ.linear z₂ + φ.trans)
      rw [QuotientAddGroup.eq]
      have hrel : -z₁ + z₂ ∈ abelianLattice := (QuotientAddGroup.leftRel_apply).mp h
      have hlin : φ.linear (-z₁ + z₂) ∈ abelianLattice := (φ.preserves_lattice _).mp hrel
      have heq : -(φ.linear z₁ + φ.trans) + (φ.linear z₂ + φ.trans) = φ.linear (-z₁ + z₂) := by
        rw [map_add, map_neg, neg_add, add_add_add_comm, neg_add_cancel, add_zero]
      rw [heq]
      exact hlin)

/-- The induced holomorphic map on the Kummer K3 resolution `Km(A) = Bl_{A[2]}(A) / ⟨±1⟩`
from a holomorphic affine involution `φ` of `A` commuting with `±1`, acting on the smooth
locus via `[p] ↦ [φ(p)]` and on the exceptional `ℙ¹`-divisors via `(p, [v]) ↦ (φ(p), [L(v)])`. -/
noncomputable def AffineAutA.inducedOnKummer (φ : AffineAutA)
    (hcomm : ∀ p : AbelianSurface, φ.toFun (-p) = -φ.toFun p)
    (hinv : ∀ p : AbelianSurface, φ.toFun (φ.toFun p) = p) :
    KummerSurface → KummerSurface
  | Sum.inl q =>
      Sum.inl <| Quotient.liftOn q
        (fun x ↦ Quotient.mk kummerSmoothSetoid
          ⟨φ.toFun x.1, fun hsing ↦ x.2 <| by
            have h1 : φ.toFun (φ.toFun x.1) = φ.toFun (-φ.toFun x.1) := congrArg φ.toFun hsing
            rw [hinv, hcomm, hinv] at h1
            exact h1⟩)
        (by
          intro x y hxy
          apply Quotient.sound
          rcases hxy with h | h
          · exact Or.inl (congrArg φ.toFun h)
          · exact Or.inr ((congrArg φ.toFun h).trans (hcomm y.1)))
  | Sum.inr ⟨p, ℓ⟩ =>
      Sum.inr
        ⟨⟨φ.toFun p.1, by
            change φ.toFun p.1 = -φ.toFun p.1
            rw [← hcomm p.1]
            exact congrArg φ.toFun p.2⟩,
          Projectivization.map φ.linear.toLinearMap φ.linear.injective ℓ⟩

/-- There exists a holomorphic affine automorphism of `A = ℂ² / (ℤ + iℤ)²` commuting with `±1`
that induces a fixed-point-free anti-symplectic (Enriques) involution on the Kummer K3 surface
`Km(A) = Bl_{A[2]}(A) / ⟨±1⟩`. -/
theorem main :
    ∃ (φ : AffineAutA)
      (hcomm : ∀ p : AbelianSurface, φ.toFun (-p) = -φ.toFun p)
      (hinv : ∀ p : AbelianSurface, φ.toFun (φ.toFun p) = p),
      (∀ x : KummerSurface,
        φ.inducedOnKummer hcomm hinv (φ.inducedOnKummer hcomm hinv x) = x) ∧
      (∀ x : KummerSurface, φ.inducedOnKummer hcomm hinv x ≠ x) ∧
      LinearMap.det φ.linear.toLinearMap = (-1 : ℂ) := by
  sorry

end OMA.S_mo_119582
