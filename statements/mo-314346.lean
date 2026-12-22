import Mathlib

/-!
# Modal principles of field extensions

Source: https://mathoverflow.net/questions/314346/modal-principles-of-field-extensions

This answers the original main question for the class of all fields.
A world is a field, accessibility is existence of a unital field embedding,
and each propositional atom is replaced by a parameter-free sentence of the
first-order language of rings. S4.2 is presented by validity on finite
directed preorders, as in Hamkins–Löwe, Theorem 10.
-/

namespace OMA.S_mo_314346

open scoped TensorProduct

universe u

/-- A world in the potentialist system of fields. -/
structure FieldWorld where
  carrier : Type u
  field : Field carrier

instance (F : FieldWorld.{u}) : Field F.carrier := F.field

namespace FieldWorld

/-- Bundle a field as a world. -/
abbrev of (K : Type u) [Field K] : FieldWorld.{u} := ⟨K, inferInstance⟩

/-- A field is accessible if it admits a unital embedding of the source field. -/
def access (F G : FieldWorld.{u}) : Prop := Nonempty (F.carrier →+* G.carrier)

end FieldWorld

end OMA.S_mo_314346

namespace MO314346

open FirstOrder

local instance fieldLanguage (K : Type*) [Ring K] : FirstOrder.Ring.CompatibleRing K :=
  FirstOrder.Ring.compatibleRingOfRing K

/-- Pull the ordinary field operations back to the standard first-order language of rings. -/
def fieldRealizes (K : Type*) [Field K] (φ : Language.ring.Sentence) : Prop :=
  φ.Realize K

end MO314346

namespace OMA.S_mo_314346

/-- Modal formulas in the usual basis of falsity, implication, and necessity. -/
inductive ModalFormula where
  | atom : ℕ → ModalFormula
  | falsum : ModalFormula
  | impl : ModalFormula → ModalFormula → ModalFormula
  | box : ModalFormula → ModalFormula

namespace ModalFormula

/-- Kripke truth with an arbitrary accessibility relation and valuation. -/
def Holds {W : Type*} (r : W → W → Prop) (v : ℕ → W → Prop) (w : W) :
    ModalFormula → Prop
  | atom i => v i w
  | falsum => False
  | impl φ ψ => Holds r v w φ → Holds r v w ψ
  | box φ => ∀ w', r w w' → Holds r v w' φ

end ModalFormula

end OMA.S_mo_314346

namespace OMA.S_mo_314346

open ModalFormula MO314346

universe u

abbrev RingSentence := FirstOrder.Language.ring.Sentence

/-- The validity defined in the question, with genuine ring-language substitutions. -/
def validInFields (φ : ModalFormula) : Prop :=
  ∀ (substitute : ℕ → RingSentence) (F : FieldWorld.{u}),
    Holds FieldWorld.access (fun i E => fieldRealizes E.carrier (substitute i)) F φ

/-- The usual finite directed-preorder presentation of S4.2. -/
def validS42 (φ : ModalFormula) : Prop :=
  ∀ (W : Type) [Fintype W] (r : W → W → Prop), Reflexive r → Transitive r →
    (∀ x y, ∃ z, r x z ∧ r y z) → ∀ (v : ℕ → W → Prop) (w : W), Holds r v w φ

theorem main : ∀ φ : ModalFormula, validInFields.{u} φ ↔ validS42 φ := by
  sorry

end OMA.S_mo_314346
