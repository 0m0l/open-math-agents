import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Finite localizations of the Serre group connecting class

Source: https://mathoverflow.net/questions/280419

Let `E` be a Galois CM field. Over an `E`-algebra the split Serre torus
has points given by homomorphisms from its character lattice to the units.
The additive notation on the target writes the multiplicative coboundary
`b⁻¹ * σ(b)` as `σ • b - b`.

The hypothesis on `z` is the formula for the connecting cocycle of a
Galois-fixed adelic coset with representative `a`. A finite place `w` of `E`
lies over a rational prime. An element of the decomposition group fixes `w`,
so the `w` component of the conjugate adele is the conjugate of its `w`
component. This is the coefficient equivariance in the statement. For the
absolute local Galois group, take `L` to be a separable closure of the local
base field, `embed` the chosen embedding of the completion into `L`, and
`res` restriction to `E`. The equality with a coboundary then says that the
image in the absolute local first cohomology group is zero.
-/

namespace OMA.S_mo_280419

open NumberField IsDedekindDomain

universe u v t

variable (E : Type u) [Field E] [NumberField E] [IsCMField E]

abbrev Adeles := FiniteAdeleRing (𝓞 E) E

noncomputable abbrev conjugation : Gal(E/ℚ) :=
  (IsCMField.complexConj E).restrictScalars ℚ

/-- Characters of the Serre torus, using one embedding of `E` to identify its
embeddings with its Galois group. -/
noncomputable def characters : AddSubgroup (Gal(E/ℚ) → ℤ) where
  carrier := {f | ∃ k : ℤ, ∀ σ, f σ + f (σ * conjugation E) = k}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun σ => ?_⟩
    change (f σ + g σ) + (f (σ * conjugation E) + g (σ * conjugation E)) = k + l
    rw [← hk σ, ← hl σ]
    ac_rfl
  neg_mem' := by
    rintro f ⟨k, hk⟩
    exact ⟨-k, fun σ => by
      change -f σ + -f (σ * conjugation E) = -k
      rw [← neg_add_rev, add_comm, hk σ]⟩

/-- Pullback of a character by the inverse of its Galois action. -/
noncomputable def pullCharacter (σ : Gal(E/ℚ)) : characters E →+ characters E where
  toFun f := ⟨fun τ => f.val (σ * τ), by
    rcases f.property with ⟨k, hk⟩
    refine ⟨k, fun τ => ?_⟩
    change f.val (σ * τ) + f.val (σ * (τ * conjugation E)) = k
    rw [← mul_assoc]
    exact hk (σ * τ)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Points of the split Serre torus over a coefficient ring. -/
abbrev Points (R : Type*) [CommRing R] := characters E →+ Additive Rˣ

/-- A change of coefficients on Serre torus points. -/
noncomputable def mapPoints {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Points E R →+ Points E S where
  toFun a := (Units.map φ.toMonoidHom).toAdditive.comp a
  map_zero' := by
    apply AddMonoidHom.ext
    intro χ
    exact map_zero (Units.map φ.toMonoidHom).toAdditive
  map_add' a b := by
    apply AddMonoidHom.ext
    intro χ
    exact map_add (Units.map φ.toMonoidHom).toAdditive (a χ) (b χ)

/-- Apply the coefficient action and the inverse character action to a point. -/
noncomputable def actOnPoints {R : Type*} [CommRing R]
    (σ : Gal(E/ℚ)) (φ : R →+* R) (a : Points E R) : Points E R :=
  mapPoints E φ (a.comp (pullCharacter E σ))

/-- The canonical projection from finite adeles to the completion at `w`. -/
noncomputable def project (w : HeightOneSpectrum (𝓞 E)) : Adeles E →+* w.adicCompletion E where
  toFun a := a w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The restricted connecting cocycle is a coboundary at every finite place. -/
theorem main :
    ∀ (E : Type u) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E]
      (adelicAction : Gal(E/ℚ) →* (Adeles E ≃+* Adeles E))
      (a : Points E (Adeles E)) (z : Gal(E/ℚ) → Points E E),
      (∀ σ, mapPoints E (algebraMap E (Adeles E)) (z σ) =
        actOnPoints E σ (adelicAction σ).toRingHom a - a) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (L : Type v) [Field L]
      (embed : w.adicCompletion E →+* L) (D : Type t) [Group D]
      (res : D →* Gal(E/ℚ)) (localAction : D →* (L ≃+* L)),
      (∀ d, (embed.comp (project E w)).comp (adelicAction (res d)).toRingHom =
        (localAction d).toRingHom.comp (embed.comp (project E w))) →
      ∃ b : Points E L, ∀ d,
        mapPoints E (embed.comp (algebraMap E (w.adicCompletion E))) (z (res d)) =
          actOnPoints E (res d) (localAction d).toRingHom b - b := by sorry

end OMA.S_mo_280419
