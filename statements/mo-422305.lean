import Mathlib

/-!
# Projective collineations without a basis

Source: https://mathoverflow.net/questions/422305

The fundamental theorem is stated in its usual incidence-geometric range,
projective dimension at least two. This range is expressed by saying that
no two vectors span the underlying space. No basis or dimension cardinal
is assumed.
-/

namespace OMA.S_mo_422305


variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Membership in the linear span of two vectors. -/
def InPlane (x y z : V) : Prop :=
  ∃ a b : k, a • x + b • y = z

/-- A projective map sends the direction of the first vector to the second. -/
def Represents (f : Projectivization k V ≃ Projectivization k V) (x y : V) : Prop :=
  ∃ (hx : x ≠ 0) (hy : y ≠ 0), f (Projectivization.mk k x hx) = Projectivization.mk k y hy

/-- A projective collineation preserves and reflects incidence with every projective line. -/
def PreservesLines (f : Projectivization k V ≃ Projectivization k V) : Prop :=
  ∀ ⦃x y z x' y' z' : V⦄, Represents f x x' → Represents f y y' → Represents f z z' →
    (InPlane (k := k) x y z ↔ InPlane (k := k) x' y' z')

theorem main :
    ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V],
      (∀ x y : V, ∃ z : V, ¬ InPlane (k := k) x y z) →
      ∀ f : Projectivization k V ≃ Projectivization k V, PreservesLines f →
        ∃ (σ : k ≃+* k) (F : V ≃+ V),
          (∀ (a : k) (x : V), F (a • x) = σ a • F x) ∧
          (∀ x : V, x ≠ 0 → Represents f x (F x)) := by
  sorry

end OMA.S_mo_422305
