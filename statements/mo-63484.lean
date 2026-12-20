import Mathlib.Logic.Basic

namespace OMA.S_mo_63484

/-- An abelian group with an integer-valued alternating (symplectic) bilinear form,
    modeling the middle cohomology `H^{2k+1}(M; Z)/tors` of a `(4k+2)`-manifold `M`
    equipped with its cup-product intersection pairing. -/
structure SymplecticModule where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  omega : Carrier → Carrier → Int
  omega_alt : ∀ x, omega x x = 0
  omega_skew : ∀ x y, omega x y = - omega y x
  omega_add_left : ∀ x y z, omega (add x y) z = omega x z + omega y z
  omega_add_right : ∀ x y z, omega x (add y z) = omega x y + omega x z
  omega_neg_left : ∀ x y, omega (neg x) y = - omega x y
  omega_neg_right : ∀ x y, omega x (neg y) = - omega x y

/-- Subtraction in a symplectic module. -/
def smSub (V : SymplecticModule) (x y : V.Carrier) : V.Carrier :=
  V.add x (V.neg y)

/-- A symplectic automorphism `A ∈ Sp(V, ω)` (modeling the induced action `φ_*` of a
    diffeomorphism `φ` of a `(4k+2)`-manifold on middle cohomology). -/
structure SymplecticAuto (V : SymplecticModule) where
  toFun : V.Carrier → V.Carrier
  invFun : V.Carrier → V.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_add : ∀ x y, toFun (V.add x y) = V.add (toFun x) (toFun y)
  inv_map_add : ∀ x y, invFun (V.add x y) = V.add (invFun x) (invFun y)
  map_omega : ∀ x y, V.omega (toFun x) (toFun y) = V.omega x y

/-- Identity symplectic automorphism. -/
def autoId (V : SymplecticModule) : SymplecticAuto V where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  inv_map_add := fun _ _ => rfl
  map_omega := fun _ _ => rfl

/-- Inverse of a symplectic automorphism. -/
def autoInv {V : SymplecticModule} (A : SymplecticAuto V) : SymplecticAuto V where
  toFun := A.invFun
  invFun := A.toFun
  left_inv := A.right_inv
  right_inv := A.left_inv
  map_add := A.inv_map_add
  inv_map_add := A.map_add
  map_omega := fun x y => by
    have h := A.map_omega (A.invFun x) (A.invFun y)
    rw [A.right_inv, A.right_inv] at h
    exact h.symm

/-- Composition `A ∘ B` of symplectic automorphisms. -/
def autoComp {V : SymplecticModule} (A B : SymplecticAuto V) : SymplecticAuto V where
  toFun := fun x => A.toFun (B.toFun x)
  invFun := fun x => B.invFun (A.invFun x)
  left_inv := fun x => by rw [A.left_inv, B.left_inv]
  right_inv := fun x => by rw [B.right_inv, A.right_inv]
  map_add := fun x y => by rw [B.map_add, A.map_add]
  inv_map_add := fun x y => by rw [A.inv_map_add, B.inv_map_add]
  map_omega := fun x y => by rw [A.map_omega, B.map_omega]

/-- Conjugation `P A P⁻¹` of a symplectic automorphism `A` by `P`. -/
def autoConj {V : SymplecticModule} (P A : SymplecticAuto V) : SymplecticAuto V :=
  autoComp P (autoComp A (autoInv P))

/-- Orthogonal direct sum `V₁ ⊕ V₂` of two symplectic modules. -/
def smDirectSum (V₁ V₂ : SymplecticModule) : SymplecticModule where
  Carrier := V₁.Carrier × V₂.Carrier
  zero := (V₁.zero, V₂.zero)
  add := fun u v => (V₁.add u.1 v.1, V₂.add u.2 v.2)
  neg := fun u => (V₁.neg u.1, V₂.neg u.2)
  add_assoc := fun u v w => Prod.ext (V₁.add_assoc u.1 v.1 w.1) (V₂.add_assoc u.2 v.2 w.2)
  add_comm := fun u v => Prod.ext (V₁.add_comm u.1 v.1) (V₂.add_comm u.2 v.2)
  zero_add := fun u => Prod.ext (V₁.zero_add u.1) (V₂.zero_add u.2)
  add_neg := fun u => Prod.ext (V₁.add_neg u.1) (V₂.add_neg u.2)
  omega := fun u v => V₁.omega u.1 v.1 + V₂.omega u.2 v.2
  omega_alt := fun u => by rw [V₁.omega_alt, V₂.omega_alt]; rfl
  omega_skew := fun u v => by
    rw [V₁.omega_skew, V₂.omega_skew]
    omega
  omega_add_left := fun u v w => by
    rw [V₁.omega_add_left, V₂.omega_add_left]
    omega
  omega_add_right := fun u v w => by
    rw [V₁.omega_add_right, V₂.omega_add_right]
    omega
  omega_neg_left := fun u v => by
    rw [V₁.omega_neg_left, V₂.omega_neg_left]
    omega
  omega_neg_right := fun u v => by
    rw [V₁.omega_neg_right, V₂.omega_neg_right]
    omega

/-- Direct sum `A₁ ⊕ A₂` of symplectic automorphisms on `V₁ ⊕ V₂`. -/
def autoDirectSum {V₁ V₂ : SymplecticModule}
    (A₁ : SymplecticAuto V₁) (A₂ : SymplecticAuto V₂) :
    SymplecticAuto (smDirectSum V₁ V₂) where
  toFun := fun u => (A₁.toFun u.1, A₂.toFun u.2)
  invFun := fun u => (A₁.invFun u.1, A₂.invFun u.2)
  left_inv := fun u => Prod.ext (A₁.left_inv u.1) (A₂.left_inv u.2)
  right_inv := fun u => Prod.ext (A₁.right_inv u.1) (A₂.right_inv u.2)
  map_add := fun u v => Prod.ext (A₁.map_add u.1 v.1) (A₂.map_add u.2 v.2)
  inv_map_add := fun u v => Prod.ext (A₁.inv_map_add u.1 v.1) (A₂.inv_map_add u.2 v.2)
  map_omega := fun u v => by
    change V₁.omega (A₁.toFun u.1) (A₁.toFun v.1) + V₂.omega (A₂.toFun u.2) (A₂.toFun v.2) =
      V₁.omega u.1 v.1 + V₂.omega u.2 v.2
    rw [A₁.map_omega, A₂.map_omega]

/-- The Meyer kernel submodule `K(A, B) = { (x, y) ∈ V × V | (A⁻¹ - I) x + (B - I) y = 0 }`. -/
def InMeyerKernel {V : SymplecticModule} (A B : SymplecticAuto V) (u : V.Carrier × V.Carrier) : Prop :=
  V.add (smSub V (A.invFun u.1) u.1) (smSub V (B.toFun u.2) u.2) = V.zero

/-- The Meyer bilinear form `Q_{A, B}((x₁, y₁), (x₂, y₂)) = ω(x₁ + y₁, (I - B) y₂)` whose
    signature computes the Meyer signature cocycle for `(4k+4)`-manifolds bounding mapping tori. -/
def meyerForm {V : SymplecticModule} (B : SymplecticAuto V)
    (u v : V.Carrier × V.Carrier) : Int :=
  V.omega (V.add u.1 u.2) (smSub V v.2 (B.toFun v.2))

/-- Algebraic properties of the Meyer signature form `Q_{A, B}` on `K(A, B)` for any symplectic
    module `(V, ω)` and symplectic automorphisms `A, B, P ∈ Sp(V, ω)`:
    1. Symmetry on `K(A, B)`.
    2. Bi-additivity in both arguments.
    3. Conjugation invariance under `(x, y) ↦ (P x, P y)` from `K(A, B)` to `K(P A P⁻¹, P B P⁻¹)`.
    4. Inversion skew-symmetry under `(x, y) ↦ (y, x)` from `K(A, B)` to `K(B⁻¹, A⁻¹)`.
    5. Vanishing when `A = I`, `B = I`, or `B = A⁻¹`.
    6. Orthogonal direct-sum additivity on `V₁ ⊕ V₂`. -/
theorem main :
    (∀ (V : SymplecticModule) (A B : SymplecticAuto V) (u v : V.Carrier × V.Carrier),
      InMeyerKernel A B u → InMeyerKernel A B v →
      meyerForm B u v = meyerForm B v u) ∧
    (∀ (V : SymplecticModule) (B : SymplecticAuto V) (u₁ u₂ v₁ v₂ : V.Carrier × V.Carrier),
      meyerForm B (V.add u₁.1 u₂.1, V.add u₁.2 u₂.2) v₁ = meyerForm B u₁ v₁ + meyerForm B u₂ v₁ ∧
      meyerForm B u₁ (V.add v₁.1 v₂.1, V.add v₁.2 v₂.2) = meyerForm B u₁ v₁ + meyerForm B u₁ v₂) ∧
    (∀ (V : SymplecticModule) (P A B : SymplecticAuto V) (u v : V.Carrier × V.Carrier),
      InMeyerKernel A B u →
      InMeyerKernel (autoConj P A) (autoConj P B) (P.toFun u.1, P.toFun u.2) ∧
      meyerForm (autoConj P B) (P.toFun u.1, P.toFun u.2) (P.toFun v.1, P.toFun v.2) =
        meyerForm B u v) ∧
    (∀ (V : SymplecticModule) (A B : SymplecticAuto V) (u v : V.Carrier × V.Carrier),
      InMeyerKernel A B u → InMeyerKernel A B v →
      InMeyerKernel (autoInv B) (autoInv A) (u.2, u.1) ∧
      meyerForm (autoInv A) (u.2, u.1) (v.2, v.1) = - meyerForm B u v) ∧
    (∀ (V : SymplecticModule) (A B : SymplecticAuto V) (u v : V.Carrier × V.Carrier),
      (InMeyerKernel (autoId V) B v → meyerForm B u v = 0) ∧
      meyerForm (autoId V) u v = 0 ∧
      (InMeyerKernel A (autoInv A) u → meyerForm (autoInv A) u v = 0)) ∧
    (∀ (V₁ V₂ : SymplecticModule) (B₁ : SymplecticAuto V₁) (B₂ : SymplecticAuto V₂)
      (x₁ y₁ x₂ y₂ : V₁.Carrier) (x₁' y₁' x₂' y₂' : V₂.Carrier),
      meyerForm (autoDirectSum B₁ B₂) ((x₁, x₁'), (y₁, y₁')) ((x₂, x₂'), (y₂, y₂')) =
        meyerForm B₁ (x₁, y₁) (x₂, y₂) + meyerForm B₂ (x₁', y₁') (x₂', y₂')) := by
  sorry

end OMA.S_mo_63484
