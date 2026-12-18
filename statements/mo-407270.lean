import Mathlib
/-! # What is the fundamental group in noncommutative geometry à la Efimov, Kaledin, Vologodsky?
https://mathoverflow.net/questions/407270

A pointed answer is to take the core (space of objects and equivalences) of the dg nerve. Its fundamental groupoid is the core of H⁰. At a base object only its dg endomorphism algebra enters. We use precisely the low-degree data needed: Z is the ring of closed degree-zero endomorphisms, M the degree-minus-one endomorphisms, d their differential into Z. Left and right composition by cycles commute with d by Leibniz. The formula identifies the loop group with homotopy-invertible cycles modulo boundaries and gives invariance under a pointed dg map inducing an isomorphism on H⁰ (in particular a pointed quasi-equivalence).
-/
namespace OMA.S_mo_407270
universe u
structure LocalData where
  Z : Type u
  M : Type u
  [ringZ : Ring Z]
  [addM : AddCommGroup M]
  d : M →+ Z
  left : Z → M → M
  right : M → Z → M
  dl : ∀ a h, d (left a h) = a * d h
  dr : ∀ h a, d (right h a) = d h * a
instance (A : LocalData) : Ring A.Z := A.ringZ
instance (A : LocalData) : AddCommGroup A.M := A.addM

def boundaries (A : LocalData) : Ideal A.Z where
  carrier := Set.range A.d
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,map_add ..⟩
  zero_mem' := ⟨0,map_zero _⟩
  smul_mem' := by rintro a _ ⟨b,rfl⟩; exact ⟨A.left a b,A.dl ..⟩
instance (A : LocalData) : (boundaries A).IsTwoSided where
  mul_mem_of_left := by rintro a b ⟨h,rfl⟩; exact ⟨A.right h _, A.dr ..⟩
abbrev H0 (A : LocalData) := A.Z ⧸ boundaries A
abbrev cls (A : LocalData) := Ideal.Quotient.mk (boundaries A)
open CategoryTheory
abbrev loops (A : LocalData) := Aut (SingleObj.star (H0 A))
abbrev underlying (A : LocalData) (p : loops A) : H0 A := (SingleObj.toEnd _).symm p.hom
theorem main : (∀ A : LocalData.{u}, ∃ e : loops A ≃* (H0 A)ˣ, ∀ a : A.Z,
  (∃ p : loops A, (e p : H0 A) = cls A a) ↔
  ∃ b : A.Z, ∃ h k : A.M, A.d h = a*b-1 ∧ A.d k = b*a-1) ∧
  (∀ (A B : LocalData.{u}) (f : A.Z →+* B.Z),
    (∀ x, (∃ h, A.d h = x) ↔ ∃ k, B.d k = f x) →
    (∀ y, ∃ x h, B.d h = y - f x) →
    ∃ E : loops A ≃* loops B, ∀ p a,
      underlying A p = cls A a → underlying B (E p) = cls B (f a)) := by sorry
end OMA.S_mo_407270
