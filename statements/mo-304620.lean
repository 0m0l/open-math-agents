import Mathlib

/-!
# Descent of the maximal unramified subextension from localization

Source: https://mathoverflow.net/questions/304620

Let `Z = L^{G_w}` be the decomposition field. Write `C = K_v` and `U = L_w`
for the local fields in Neukirch's Proposition 9.6. For infinite extensions,
`U` denotes the algebraic localization, the compositum of `C` and `L`.

The question asks how the maximality assertion descends from the local case.
The common ambient field is `U`, with `Z` and `C` carrying the restricted
valuation. The image of `Z` is dense in `C` since it already contains the
dense image of `K`. The restriction isomorphism in the question identifies
`Gal(U/C)` with `Gal(L/Z)` and carries the local inertia group `J` to `I_w`.
If `U^J/C` is maximal unramified, then `L^{I_w}/Z` is maximal unramified.
The latter is the intersection with `L` of the former by the action
compatibility of the restriction isomorphism.

A finite extension is unramified if its residue field extension is separable
and has the same degree. An arbitrary extension is unramified if each of its
elements belongs to a finite unramified subextension. No discreteness or
finiteness of the ambient Galois extensions is assumed.
-/

namespace OMA.S_mo_304620

open IsLocalRing

variable {U : Type*} [Field U]

/-- The inclusion of a pullback valuation ring in the given valuation ring. -/
def valuationRingMap {F : Type*} [Field F] (V : ValuationSubring U) (f : F →+* U) :
    V.comap f →+* V where
  toFun x := ⟨f x, x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

instance {F : Type*} [Field F] (V : ValuationSubring U) (f : F →+* U) :
    IsLocalHom (valuationRingMap V f) where
  map_nonunit x hx := by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hmul : f x.val * y.val = 1 := congrArg Subtype.val hy
    have hi : f (x.val⁻¹) ∈ V := by
      rw [map_inv₀, inv_eq_of_mul_eq_one_right hmul]
      exact y.property
    have hx0 : x.val ≠ 0 := by
      intro h
      simp [h] at hmul
    exact ⟨⟨x.val⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- The residue field of a subfield, embedded in the ambient residue field. -/
noncomputable def residueImage (V : ValuationSubring U) (E : Subfield U) :
    Subfield (ResidueField V) :=
  (ResidueField.map (valuationRingMap V E.subtype)).fieldRange

/-- Residue separability and equality of degrees for a specified finite degree. -/
def residueDegreeCondition {k : Type*} [Field k] (A B : Subfield k) (n : ℕ) : Prop :=
  ∃ h : A ≤ B,
    letI := (Subfield.inclusion h).toAlgebra
    Module.finrank A B = n ∧ Algebra.IsSeparable A B

/-- Neukirch's definition for finite subextensions carrying the restricted valuation. -/
def FiniteUnramified {F E : Type*} [Field F] [Field E] [Algebra F E]
    (V : ValuationSubring U) (f : E →+* U) (M : IntermediateField F E) : Prop :=
  FiniteDimensional F M ∧
    residueDegreeCondition
      (residueImage V (f.comp (algebraMap F E)).fieldRange)
      (residueImage V (M.toSubfield.map f))
      (Module.finrank F M)

/-- A union of finite unramified subextensions. -/
def Unramified {F E : Type*} [Field F] [Field E] [Algebra F E]
    (V : ValuationSubring U) (f : E →+* U) (M : IntermediateField F E) : Prop :=
  ∀ x ∈ M, ∃ N : IntermediateField F E, N ≤ M ∧ x ∈ N ∧ FiniteUnramified V f N

/-- Inertia as a subgroup of the ambient Galois group. -/
noncomputable def localInertia (C : Type*) [Field C] [Algebra C U]
    (V : ValuationSubring U) : Subgroup (U ≃ₐ[C] U) :=
  (V.inertiaSubgroup C).map (V.decompositionSubgroup C).subtype

theorem main : ∀
    {Z L C U Γ : Type*} [Field Z] [Field L] [Field C] [Field U]
    [LinearOrderedCommGroupWithZero Γ] [Valued U Γ]
    [Algebra Z L] [Algebra L U] [Algebra C U]
    [IsGalois Z L] [IsGalois C U]
    (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
    (_ : ∀ (σ : U ≃ₐ[C] U) (x : L),
      algebraMap L U (e σ x) = σ (algebraMap L U x))
    (_ : Set.range (algebraMap C U) ⊆
      closure (Set.range ((algebraMap L U).comp (algebraMap Z L)))),
    let J := localInertia C (Valued.v : Valuation U Γ).valuationSubring
    IsGreatest
      {M : IntermediateField C U |
        Unramified (Valued.v : Valuation U Γ).valuationSubring (RingHom.id U) M}
      (IntermediateField.fixedField J) →
    IsGreatest
      {M : IntermediateField Z L |
        Unramified (Valued.v : Valuation U Γ).valuationSubring (algebraMap L U) M}
      (IntermediateField.fixedField (J.map e.toMonoidHom)) := by sorry

end OMA.S_mo_304620
