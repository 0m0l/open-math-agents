import Mathlib

/-!
# Curves on rational surfaces and Lang's conjecture for M_g

Source: https://mathoverflow.net/questions/307600
Credit: @qadmium
Conventions: work over ℂ and use rational surfaces, as in the title and the last paragraph. A base-point-free pencil is given by its map to ℙ¹. Its image in moduli is a curve precisely when two smooth members differ up to isomorphism (Sernesi, arXiv:math/0702865v4, §1). Genus is read from the rank of the abelianized topological fundamental group.
A proper closed set containing all these images is equivalent to a nonempty open in smooth moduli missed by every such pencil: smooth moduli is open dense (Stacks 0E9C), and the classifying images are closures of the images on smooth fibers. Openness can be checked on all families since these include the universal family of pluricanonically embedded curves on the Hilbert locus. See Edidin, arXiv:math/9805101, Definition 4.1 and Proposition 4.2, and Morrison, arXiv:0810.2340, §3.3.
-/

namespace OMA.S_mo_307600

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

def SmoothRationalSurface (S : Space) : Prop :=
  IsIntegral S.left ∧ Smooth S.hom ∧
  (∃ (n : ℕ) (j : S ⟶ projSpace n), IsClosedImmersion j.left) ∧
  ∃ (T : Space) (_ : Nonempty T.left) (a : T ⟶ S) (b : T ⟶ projSpace 2),
    IsOpenImmersion a.left ∧ IsOpenImmersion b.left

def Curve (g : ℕ) (C : Space) : Prop :=
  IsIntegral C.left ∧ Smooth C.hom ∧ IsProper C.hom ∧ topologicalKrullDim C.left = 1 ∧
  ∃ x : Pt C, Nonempty (Abelianization (FundamentalGroup (Pt C) x) ≃*
    Multiplicative (Fin (2*g) → ℤ))

noncomputable def fiberAt {X T : Space} (f : X ⟶ T) (t : Pt T) : Space :=
  Over.mk (pullback.snd f.left t.mor)

def ModuliOpen (g : ℕ) (U : Set Space) : Prop :=
  U.Nonempty ∧ (∀ C ∈ U, Curve g C) ∧
  (∀ C ∈ U, ∀ D : Space, Nonempty (C ≅ D) → D ∈ U) ∧
  ∀ (X T : Space) (f : X ⟶ T), LocallyOfFiniteType T.hom → QuasiCompact T.hom →
    Smooth f.left → IsProper f.left → (∀ t : Pt T, Curve g (fiberAt f t)) →
    ZariskiOpen {t : Pt T | fiberAt f t ∈ U}

def AvoidsPencils (g : ℕ) (U : Set Space) : Prop :=
  ∀ (S : Space) (f : S ⟶ projSpace 1), SmoothRationalSurface S → IsDominant f.left →
    ∀ V : Set (Pt (projSpace 1)), ZariskiOpen V →
      (∀ t ∈ V, Curve g (fiberAt f t)) →
      (∃ s ∈ V, ∃ t ∈ V, ¬ Nonempty (fiberAt f s ≅ fiberAt f t)) →
      ∀ t ∈ V, fiberAt f t ∉ U

theorem main :
    ∃ g₀ : ℕ, 2 ≤ g₀ ∧ ∀ g : ℕ, g₀ ≤ g →
      ∃ U : Set Space, ModuliOpen g U ∧ AvoidsPencils g U := by
  sorry

end

end OMA.S_mo_307600
