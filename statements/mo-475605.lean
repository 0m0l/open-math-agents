import Mathlib

/-!
# Group structure on integral points of an affine conic

Source: https://mathoverflow.net/questions/475605

Write the conic as a norm fiber of the quadratic algebra with generator
satisfying ω² = aω - 1. Over the localization, translation by the specified
point identifies this fiber with the norm-one group. The splitting data
are expressed through the two factors of the quadratic algebra and the
product norm. In the generic fiber the quadratic algebra is a field, and
the descent formula exchanges the two split coordinates, up to applying
the field automorphism to their coefficients. The coordinates of a norm-one
element are mutual inverses, so the nontrivial automorphism acts as minus one
on the character group of the split torus. This gives a nonsplit torus.
When b = 0, localization is the zero ring, with empty spectrum, and
the only integral point is the origin.

An integral norm-one unit acts on integral points by multiplication.
For the norm-seven fiber with a = 1, even two points whose sections lie
in the relative smooth locus can have a nonintegral product for the
translated group law.
-/

namespace OMA.S_mo_475605

abbrev Quad (R : Type) [CommRing R] (a : R) := QuadraticAlgebra R (-1) a

abbrev Conic {R : Type} [CommRing R] (a c : R) :=
  {z : Quad R a // z.norm = c}

abbrev NormOne {R : Type} [CommRing R] (a : R) := unitary (Quad R a)

abbrev Base (a b : ℤ) := Localization.Away (b * (a ^ 2 - 4))

/-- A section lies in the relative smooth locus exactly when its two
partial derivatives generate the unit ideal of the integers. -/
def Smooth {a : ℤ} (z : Quad ℤ a) : Prop :=
  IsCoprime (2 * z.re + a * z.im) (a * z.re + 2 * z.im)

/-- The integer norm fiber and its translated multiplication fail closure
when this equation has no integral solution. -/
def IntegralProduct {a : ℤ} (z₀ x y : Quad ℤ a) : Prop :=
  ∃ w : Quad ℤ a, w * z₀ = x * y

/-- The splitting of the quadratic algebra identifies the norm with the
product of the two coordinates. -/
def SplitNorm {R : Type} [CommRing R] (a : R) : Prop :=
  let S := Quad R a
  ∃ e : Quad S (algebraMap R S a) ≃ₐ[S] S × S,
    (∀ z, (e z).1 * (e z).2 = z.norm) ∧
    (∀ z, (e ⟨star z.re, star z.im⟩).1 = star (e z).2)

/-- Translation realizes the norm fiber as the norm-one group, with the
marked point corresponding to the identity. -/
def Translated {R : Type} [CommRing R] {a c : R} (z₀ : Conic a c) : Prop :=
  ∃ e : NormOne a ≃ Conic a c,
    (∀ u, (e u).val = z₀.val * (u : Quad R a)) ∧
    (∀ u v, (e (u * v)).val * z₀.val = (e u).val * (e v).val)

def LocalizedConclusion (a b : ℤ) : Prop :=
  let R := Base a b
  let aR := algebraMap ℤ R a
  let bR := algebraMap ℤ R b
  let S := Quad R aR
  IsUnit bR ∧ IsUnit (aR ^ 2 - 4) ∧
    Module.Free R S ∧ Module.Finite R S ∧
    (Nontrivial R → Module.FaithfullyFlat R S) ∧ SplitNorm aR ∧
    ∀ (A : Type) [CommRing A] [Algebra R A]
      (z₀ : Conic (algebraMap R A aR) (algebraMap R A (-bR))), Translated z₀

/-- All nonzero integral norm fibers contain a nontrivial subgroup for
the law translated by any chosen integral point. The subgroup is the
orbit under the integral norm-one units. -/
def IntegralSubgroup (a b : ℤ) : Prop :=
  ∀ z₀ : Conic a (-b),
    ∃ f : NormOne a ↪ Conic a (-b),
      (∀ u, (f u).val = z₀.val * (u : Quad ℤ a)) ∧
      (∀ u v, (f (u * v)).val * z₀.val = (f u).val * (f v).val) ∧
      ∃ u, f u ≠ z₀

def SmoothCounterexample : Prop :=
  ∃ z₀ z : Conic (1 : ℤ) 7,
    Smooth z₀.val ∧ Smooth z.val ∧ ¬ IntegralProduct z₀.val z.val z.val

theorem main :
    (∀ a : ℤ, a ≠ 2 → a ≠ -2 →
      ¬ Nonempty (Quad ℚ (a : ℚ) →ₐ[ℚ] ℚ)) ∧
    (∀ a b : ℤ, LocalizedConclusion a b) ∧
    (∀ a b : ℤ, b ≠ 0 → IntegralSubgroup a b) ∧
    (∀ a : ℤ, a ≠ 2 → a ≠ -2 →
      Subsingleton (Base a 0) ∧ ∀ z : Conic a 0, z.val = 0) ∧
    SmoothCounterexample := by sorry

end OMA.S_mo_475605
