import Mathlib

namespace OMA.S_mo_506519

abbrev DualNumber (R : Type*) := TrivSqZeroExt R R

structure PointDerivation (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    (p : A →ₐ[k] k) where
  toFun : A → k
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_smul' : ∀ (r : k) (a : A), toFun (r • a) = r * toFun a
  leibniz' : ∀ a b, toFun (a * b) = p a * toFun b + p b * toFun a

theorem main :
    ∀ (k A : Type*) [CommRing k] [CommRing A] [Algebra k A],
      (Nonempty (Derivation k A A ≃ {s : A →ₐ[k] DualNumber A // ∀ a, (s a).fst = a})) ∧
      (∀ (p : A →ₐ[k] k),
        Nonempty (PointDerivation k A p ≃ {s : A →ₐ[k] DualNumber k // ∀ a, (s a).fst = p a})) := by
  sorry

end OMA.S_mo_506519
