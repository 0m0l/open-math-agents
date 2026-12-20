import Mathlib

/-!
# Can a Chow motif be isomorphic to its own direct summand?

Source: https://mathoverflow.net/questions/403262
Credit: @qadmium
Conventions: Chow motives with commutative coefficients as in Yusufzai, arXiv:1310.0249, §3.4. A split epimorphism with section gives a complementary idempotent. Up to a Tate twist each motive is a retract of h(X) for smooth projective equidimensional X (use disjoint unions and products with projective spaces). Extend endomorphisms by the identity on the complement. Cycles use generic points, principal divisors use local lengths, and composition uses moving and the Tor formula (Stacks, Tags 0FFZ and 0AZR).
-/

namespace OMA.S_mo_403262

open AlgebraicGeometry CategoryTheory
open scoped Classical MonoidalCategory

noncomputable section

abbrev Cycle (Y : Scheme.{0}) (R : Type) [CommRing R] := Y →₀ R

variable {R : Type} [CommRing R] {Y Z : Scheme.{0}}

def pointDim (Y : Scheme.{0}) (x : Y) := topologicalKrullDim (closure ({x} : Set Y))

def Pure (d : ℕ) (a : Cycle Y R) : Prop :=
  ∀ x ∈ a.support, pointDim Y x = d

def atGeneric {x y : Y} (h : y ⤳ x) :=
  (Y.presheaf.stalkSpecializes h ≫ Y.residue y).hom

def colength {A : Type} [CommRing A] (a : A) : ℕ :=
  (Module.length A (A ⧸ Ideal.span {a})).toNat

def Principal (d : ℕ) (z : Cycle Y R) : Prop :=
  ∃ y : Y, pointDim Y y = ↑(d + 1) ∧
    ∃ f : Y.residueField y, f ≠ 0 ∧ ∀ x : Y,
      if h : y ⤳ x ∧ pointDim Y x = d then
        ∃ a b : (atGeneric h.1).range, b ≠ 0 ∧ a.val = f * b.val ∧
          z x = (colength a : R) - (colength b : R)
      else z x = 0

def RationallyEquivalent (d : ℕ) (a b : Cycle Y R) : Prop :=
  a - b ∈ Submodule.span R {z : Cycle Y R | Principal d z}

def intersectionNumber (n : ℕ) {x y z : Y} (h : y ⤳ x) (g : z ⤳ x) : ℤ :=
  let A := Y.presheaf.stalk x
  let M := ModuleCat.of A (A ⧸ RingHom.ker (atGeneric h))
  let N := ModuleCat.of A (A ⧸ RingHom.ker (atGeneric g))
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
    ((Module.length A (((Tor (ModuleCat A) i).obj M).obj N)).toNat : ℤ)

def ProperIntersection (d : ℕ) (a b c : Cycle Y R) : Prop :=
  (∀ y ∈ a.support, ∀ z ∈ b.support, ∀ x : Y, y ⤳ x → z ⤳ x → pointDim Y x ≤ d) ∧
  ∀ x : Y, c x = a.sum fun y r => b.sum fun z s =>
    if h : y ⤳ x ∧ z ⤳ x ∧ pointDim Y x = d then
      r * s * (intersectionNumber (3 * d) h.1 h.2.1 : R)
    else 0

def Pull (f : Z ⟶ Y) (d : ℕ) (a : Cycle Y R) (b : Cycle Z R) : Prop :=
  ∀ x : Z, b x = if pointDim Z x = ↑(2 * d) then a (f x) else 0

def push (f : Z ⟶ Y) (d : ℕ) (c : Cycle Z R) : Cycle Y R :=
  c.sum fun x r =>
    letI := (f.residueFieldMap x).hom.toAlgebra
    if pointDim Y (f x) = d then
      Finsupp.single (f x) (r * (Module.finrank (Y.residueField (f x)) (Z.residueField x) : R))
    else 0

abbrev Space (k : Type) [Field k] := Over (Spec (CommRingCat.of k))

variable {k : Type} [Field k]

def projectiveSpace (k : Type) [Field k] (n : ℕ) : Space k :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k ↥(A 0))))

def SmoothProjective (X : Space k) (d : ℕ) : Prop :=
  Smooth X.hom ∧ (∀ S ∈ irreducibleComponents X.left, topologicalKrullDim S = d) ∧
    ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n), IsClosedImmersion i.left

open CartesianMonoidalCategory

def IsDiagonal (X : Space k) (d : ℕ) (δ : Cycle (X ⊗ X).left R) : Prop :=
  ∀ x, δ x = if pointDim (X ⊗ X).left x = d ∧
    x ∈ Set.range (lift (𝟙 X) (𝟙 X)).left then 1 else 0

def CompositeIsIdentity (X : Space k) (d : ℕ) (a b : Cycle (X ⊗ X).left R) : Prop :=
  let p := fst (X ⊗ X) X
  let q := snd (X ⊗ X) X
  let p₂₃ := lift (p ≫ snd X X) q
  let p₁₃ := lift (p ≫ fst X X) q
  ∃ (u v w c : Cycle ((X ⊗ X) ⊗ X).left R) (δ : Cycle (X ⊗ X).left R),
    Pull p.left d a u ∧ Pull p₂₃.left d b v ∧
    Pure (2 * d) w ∧ RationallyEquivalent (2 * d) u w ∧
    ProperIntersection d w v c ∧ IsDiagonal X d δ ∧
    RationallyEquivalent d (push p₁₃.left d c) δ

theorem main :
    ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S],
      IsUnit (ringExpChar K : S) →
      ∀ (X : Space K) (d : ℕ), SmoothProjective X d →
      ∀ a b : Cycle (X ⊗ X).left S, Pure d a → Pure d b →
        CompositeIsIdentity X d a b → CompositeIsIdentity X d b a := by
  sorry

end

end OMA.S_mo_403262
