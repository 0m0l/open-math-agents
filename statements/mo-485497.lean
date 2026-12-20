import Mathlib

/-!
Source: https://mathoverflow.net/questions/485497/equivariant-k-theory-of-a-contractible-variety

Let `X` be a complex affine algebraic variety with an algebraic action of an
algebraic group `H`. Suppose an algebraic multiplicative-group action on `X`
commutes with `H` and contracts `X` to a point. Is pullback from the point
an isomorphism on the complexified Grothendieck rings of `H`-equivariant
algebraic vector bundles?

We use the functor of points on all commutative complex algebras, including
nonreduced test algebras. A contraction is an action of the multiplicative
affine line whose value at zero is the constant map to a complex point.
A vector bundle on an affine scheme is the image of a finite idempotent
matrix. Its linearization is a natural family of matrices acting on the
images of that idempotent over the test algebras. Exactness of equivariant
bundle sequences is tested on their underlying modules over the affine
coordinate algebra.

The theorem states surjectivity of pullback on the underlying complex vector
spaces. This is equivalent to the asked isomorphism. The contraction point
is fixed by `H`, since the two actions commute, so restriction to that point
is a left inverse of pullback. The range is the complex span of the classes
of pullbacks of representations. These are presented by identity idempotents
with a linearization independent of the point of `X`. Conversely every such
linearization comes from a representation by evaluating at the contraction
point after each base change. The quiver-variety questions are motivation and
specific follow-up questions in the source.
-/

noncomputable section

namespace OMA.S_mo_485497

open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct CategoryTheory.MonObj


abbrev Base := Over (Spec (CommRingCat.of ℂ))
abbrev Test := CommAlgCat.{0} ℂ
abbrev testSpec (B : Test) : Base := (algSpec (CommRingCat.of ℂ)).obj (op B)

abbrev Points (H : Grp Base) (B : Test) := testSpec B ⟶ H.X

def changeGroup {H : Grp Base} {B C : Test} (f : B ⟶ C) (g : Points H B) :
    Points H C := (algSpec (CommRingCat.of ℂ)).map f.op ≫ g

abbrev XPoints (A : Test) (B : Test) := A →ₐ[ℂ] B

structure Action (A : Test) (H : Grp Base) where
  act : ∀ {B : Test}, Points H B → XPoints A B → XPoints A B
  one_act : ∀ {B : Test} (x : XPoints A B), act 1 x = x
  mul_act : ∀ {B : Test} (g h : Points H B) (x : XPoints A B),
    act (g * h) x = act g (act h x)
  natural : ∀ {B C : Test} (f : B ⟶ C) (g : Points H B) (x : XPoints A B),
    f.hom.comp (act g x) = act (changeGroup f g) (f.hom.comp x)

structure Contraction {A : Test} {H : Grp Base} (a : Action A H) where
  center : XPoints A (CommAlgCat.of ℂ ℂ)
  scale : ∀ {B : Test}, B → XPoints A B → XPoints A B
  one_scale : ∀ {B : Test} (x : XPoints A B), scale 1 x = x
  mul_scale : ∀ {B : Test} (s t : B) (x : XPoints A B),
    scale (s * t) x = scale s (scale t x)
  natural : ∀ {B C : Test} (f : B ⟶ C) (t : B) (x : XPoints A B),
    f.hom.comp (scale t x) = scale (f.hom t) (f.hom.comp x)
  zero_scale : ∀ {B : Test} (x : XPoints A B),
    scale 0 x = (Algebra.ofId ℂ B).comp center
  commutes : ∀ {B : Test} (g : Points H B) (t : B) (x : XPoints A B),
    scale t (a.act g x) = a.act g (scale t x)

structure Bundle {A : Test} {H : Grp Base} (a : Action A H) where
  n : ℕ
  idem : Matrix (Fin n) (Fin n) A
  idem_sq : idem * idem = idem
  lin : ∀ {B : Test}, Points H B → XPoints A B → Matrix (Fin n) (Fin n) B
  lin_source : ∀ {B : Test} (g : Points H B) (x : XPoints A B),
    lin g x * idem.map x = lin g x
  lin_target : ∀ {B : Test} (g : Points H B) (x : XPoints A B),
    idem.map (a.act g x) * lin g x = lin g x
  lin_one : ∀ {B : Test} (x : XPoints A B), lin 1 x = idem.map x
  lin_mul : ∀ {B : Test} (g h : Points H B) (x : XPoints A B),
    lin (g * h) x = lin g (a.act h x) * lin h x
  lin_natural : ∀ {B C : Test} (f : B ⟶ C) (g : Points H B) (x : XPoints A B),
    (lin g x).map f.hom = lin (changeGroup f g) (f.hom.comp x)

variable {A : Test} {H : Grp Base} {a : Action A H}

abbrev Bundle.sections (E : Bundle a) := LinearMap.range E.idem.mulVecLin

structure BundleHom (E F : Bundle a) where
  mat : Matrix (Fin F.n) (Fin E.n) A
  source : mat * E.idem = mat
  target : F.idem * mat = mat
  equivariant : ∀ {B : Test} (g : Points H B) (x : XPoints A B),
    mat.map (a.act g x) * E.lin g x = F.lin g x * mat.map x

def BundleHom.sections {E F : Bundle a} (f : BundleHom E F) :
    E.sections →ₗ[A] F.sections :=
  (Matrix.mulVecLin f.mat ∘ₗ E.sections.subtype).codRestrict F.sections (by
    intro v
    refine ⟨f.mat.mulVec v.val, ?_⟩
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, f.target, LinearMap.comp_apply,
      Submodule.subtype_apply])

def relation (a : Action A H) : AddSubgroup (FreeAbelianGroup (Bundle a)) :=
  AddSubgroup.closure {r | ∃ (E F G : Bundle a) (f : BundleHom E F) (g : BundleHom F G),
    Function.Injective f.sections ∧ Function.Exact f.sections g.sections ∧
    Function.Surjective g.sections ∧
    r = FreeAbelianGroup.of E - FreeAbelianGroup.of F + FreeAbelianGroup.of G}

abbrev K (a : Action A H) := FreeAbelianGroup (Bundle a) ⧸ relation a

def cls (E : Bundle a) : K a :=
  (QuotientAddGroup.mk' (relation a)) (FreeAbelianGroup.of E)

def FromPoint (E : Bundle a) : Prop :=
  E.idem = 1 ∧ ∀ {B : Test} (g : Points H B) (x y : XPoints A B), E.lin g x = E.lin g y

def pullbackRange (a : Action A H) : Submodule ℂ (ℂ ⊗[ℤ] K a) :=
  Submodule.span ℂ {z | ∃ E : Bundle a, FromPoint E ∧ z = (1 : ℂ) ⊗ₜ[ℤ] cls E}

theorem main : ∀ (A : Test) [Algebra.FiniteType ℂ A] [IsReduced A] [Nontrivial A]
    (H : Grp Base), LocallyOfFiniteType H.X.hom → QuasiCompact H.X.hom →
    IsSeparated H.X.hom → ∀ (a : Action A H), Contraction a → pullbackRange a = ⊤ := by
  sorry

end OMA.S_mo_485497
