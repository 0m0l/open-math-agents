import Mathlib

/-!
# families of genus four curves with only hyperelliptic reduction

Source: https://mathoverflow.net/questions/92946
Credit: @qadmium
Conventions: Complex curves, as in the discussion of the Petri locus in M₄. Normalize the complete base if needed. Genus is read from the rank of integral H₁. Degree is the maximum cardinality of a geometric fiber in characteristic zero. Looijenga, arXiv:2211.09941, p. 7, Lemma 2.1: for nonhyperelliptic genus four, a singular canonical quadric is equivalent to one degree-three pencil up to automorphisms of its target. Only a nonempty open must meet this condition.
-/

namespace OMA.S_mo_92946

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

abbrev Base := Spec (CommRingCat.of ℂ)
abbrev Space := Over Base

structure Pt (X : Space) where
  mor : Base ⟶ X.left
  overBase : mor ≫ X.hom = 𝟙 _

instance pointTopology (X : Space) : TopologicalSpace (Pt X) :=
  TopologicalSpace.generateFrom {W | ∃ U : X.left.Opens, IsAffineOpen U ∧
    ∃ (a : Γ(U.toScheme, ⊤)) (D : Set ℂ), IsOpen D ∧
      W = {x | ∃ y : Base ⟶ U.toScheme, y ≫ U.ι = x.mor ∧
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appTop a) ∈ D}}

def ZariskiOpen {S : Space} (U : Set (Pt S)) : Prop :=
  ∃ W : S.left.Opens, U = {s | ∃ t : Base ⟶ W.toScheme, t ≫ W.ι = s.mor}

noncomputable def projSpace (n : ℕ) : Space :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(A 0))))

noncomputable def fiberAt {X T : Space} (f : X ⟶ T) (t : Pt T) : Space :=
  Over.mk (pullback.snd f.left t.mor)

def CompleteCurve (S : Space) : Prop :=
  IsIntegral S.left ∧ Smooth S.hom ∧ IsProper S.hom ∧ topologicalKrullDim S.left = 1

def GenusFour (C : Space) : Prop :=
  CompleteCurve C ∧ ∃ x : Pt C, Nonempty
    (Abelianization (FundamentalGroup (Pt C) x) ≃* Multiplicative (Fin 8 → ℤ))

def PencilOfDegree {C : Space} (f : C ⟶ projSpace 1) (d : ℕ) : Prop :=
  IsGreatest
    (Set.range fun t : Pt (projSpace 1) =>
      {x : Pt C | x.mor ≫ f.left = t.mor}.encard)
    (d : ℕ∞)

def CanonicalOnCone (C : Space) : Prop :=
  (¬ ∃ h : C ⟶ projSpace 1, PencilOfDegree h 2) ∧
  ∃ f : C ⟶ projSpace 1, PencilOfDegree f 3 ∧
    ∀ g : C ⟶ projSpace 1, PencilOfDegree g 3 →
      ∃ u : projSpace 1 ≅ projSpace 1, f ≫ u.hom = g

theorem main :
    ∃ (S X : Space) (π : X ⟶ S),
      CompleteCurve S ∧ Smooth π.left ∧ IsProper π.left ∧
      (∀ s : Pt S, GenusFour (fiberAt π s)) ∧
      (∃ s t : Pt S, ¬ Nonempty (fiberAt π s ≅ fiberAt π t)) ∧
      ∃ U : Set (Pt S), U.Nonempty ∧ ZariskiOpen U ∧
        ∀ s ∈ U, CanonicalOnCone (fiberAt π s) := by
  sorry

end

end OMA.S_mo_92946
