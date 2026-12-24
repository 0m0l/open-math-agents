import Mathlib

open CategoryTheory AlgebraicGeometry NumberField

noncomputable section
namespace OMA.S_mo_255320

namespace Horizontal

variable {X : Scheme.{0}} {R : Type} [CommRing R]

/-- Evaluate a regular function along a point with values in a ring. -/
def value (P : Spec (.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U)
    (s : Γ(X, U)) : R :=
  (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The DVR inside L at v. -/
abbrev DVR (v : FinitePlace L) := ↥(v.maximalIdeal.valuation L).integer

def genericMap (v : FinitePlace L) : Spec (.of L) ⟶ Spec (.of (DVR v)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (DVR v) L))

def baseMap (i : 𝓞 K →+* 𝓞 L) (v : FinitePlace L) : Spec (.of (DVR v)) ⟶ Spec (.of (𝓞 K)) :=
  Spec.map (CommRingCat.ofHom (((algebraMap (𝓞 L) L).comp i).codRestrict
    (v.maximalIdeal.valuation L).integer (fun a => v.maximalIdeal.valuation_le_one (K := L) (i a))))

/-- Pull a function back to the horizontal branch over v, then take its
normalized absolute value in the fraction field of the DVR. -/
def finiteFactor (v : FinitePlace L) (Q : Spec (.of (DVR v)) ⟶ X)
    {U : X.Opens} (h : ⊤ ≤ (genericMap v ≫ Q) ⁻¹ᵁ U) (s : Γ(X, U)) : ℝ :=
  v (value (genericMap v) (U := Q ⁻¹ᵁ U) h (Q.app U s))

def complexPoint (P : Spec (.of L) ⟶ X) (w : InfinitePlace L) :=
  Spec.map (CommRingCat.ofHom w.embedding) ≫ P

def infinityFactor (P : Spec (.of L) ⟶ X) {U : X.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U)
    (s : Γ(X, U)) (w : InfinitePlace L) : ℝ :=
  ‖value (complexPoint P w) (U := U) (fun {_} _ => h (by trivial)) s‖ ^ w.mult

end Horizontal

open Horizontal

/-- Horizontal product formula on a proper arithmetic scheme (in particular,
on every regular proper arithmetic surface). P ranges over all algebraic
points of the generic fibre. U may be any neighbourhood of the point,
so s may represent any rational function regular and nonzero there.
The special-point clause detects an intersection with the zero locus. -/
theorem main :
    ∀ {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
      (i : 𝓞 K →+* 𝓞 L) {X : Scheme.{0}} (π : X ⟶ Spec (.of (𝓞 K))) [IsProper π]
      (P : Spec (.of L) ⟶ X),
      P ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap (𝓞 L) L).comp i)) →
      ∃ Q : ∀ v : FinitePlace L, Spec (.of (DVR v)) ⟶ X,
        (∀ v, Q v ≫ π = baseMap i v) ∧
        ∃ e : ∀ v, genericMap v ≫ Q v = P,
          ∀ (U : X.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(X, U)), value P h s ≠ 0 →
            let F := fun v => finiteFactor v (Q v) (U := U) (by rw [e v]; exact h) s
            F.HasFiniteMulSupport ∧
            (∀ v, Q v (IsLocalRing.closedPoint (DVR v)) ∈ U →
              (F v < 1 ↔ Q v (IsLocalRing.closedPoint (DVR v)) ∉ X.basicOpen s)) ∧
            (∏ w : InfinitePlace L, infinityFactor P h s w) * (∏ᶠ v, F v) = 1 := by sorry

end OMA.S_mo_255320
