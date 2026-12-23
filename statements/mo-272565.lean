import Mathlib

/-!
# dg-categories and fully faithful functor

Source: https://mathoverflow.net/questions/272565 (mathphys, 19 June 2017)
Credit: @sobrien032

> Let $\hat{C}$ be the category of dg-$C$-modules. Is it true that the induced dg-functor
> $$\hat{F}:\hat{C}\rightarrow \hat{D}$$  is faithfull in the sense that
>
> for any $x,y\in \hat{C} $, $Hom_{\hat{C}}(a,b)\rightarrow Hom_{\hat{D}}(\hat{F}(a),\hat{F}(b))$ induces an isomorphism in homology.
>
> Edit: I'm also interested in the particular case when $F:C\rightarrow D$ is an embedding of dg-categories e.g. when $C$ is a full dg-subcategory of $D$.

`main` states the affirmative assertions, including the embedding and full dg-subcategory cases.

Conventions:
* The ground ring is a common arbitrary commutative ring. We use unbounded cochain degrees
  in ℤ, equivalently homological degrees by reindexing. A complex is represented by the
  internal direct sum of its homogeneous pieces. The differential has degree +1.
  The underlying cochain complexes and their quasi-isomorphisms use Mathlib.
* The modules are all right dg modules. The covariant induced functor is ordinary induction,
  the enriched left Kan extension of modules along the opposite functor, as in Francesco
  Genovese's answer (https://mathoverflow.net/a/363054). The induction object and its unit are
  specified by the pointwise balanced tensor universal property, i.e. the coend formula.
  Testing against all graded targets in degree zero specifies this graded tensor; the dg
  module and chain-map conditions impose its differential and action on the generators.
* By the enriched induction–restriction adjunction the requested map on hom complexes is
  identified with postcomposition by the induction unit, from Hom(M,N) to
  Hom(M,Res(Ind(N))). For this dg module Hom comparison we check injectivity and
  surjectivity on cohomology by cycles and boundaries in every degree. The source's a,b
  in that map are the universally quantified modules x,y. The word “faithfull” is
  interpreted using the explicit isomorphism criterion.
* For the edit, an embedding can be read as injective on objects and degreewise injective
  on hom complexes. We expressly include that restriction under the original quasi-isomorphism
  hypothesis. We also include the full dg-subcategory case, where the hom-complex maps are
  actual isomorphisms. All parts of the question are included.
-/

namespace OMA.S_mo_272565

open CategoryTheory

universe u

/-- A cochain complex represented on the direct sum of its homogeneous modules. -/
structure GradedComplex (R : Type u) [CommRing R] where
  V : ModuleCat.{u} R
  piece : ℤ → Submodule R V
  grading : DirectSum.IsInternal piece
  d : V →ₗ[R] V
  d_grade : ∀ {p : ℤ} {x : V}, x ∈ piece p → d x ∈ piece (p + 1)
  d_squared : ∀ x, d (d x) = 0

variable {R : Type u} [CommRing R]

/-- The restriction of the differential to the component in degree n. -/
abbrev GradedComplex.componentD (X : GradedComplex R) (n : ℤ) :
    ModuleCat.of R (X.piece n) ⟶ ModuleCat.of R (X.piece (n + 1)) :=
  ModuleCat.ofHom ((X.d.comp (X.piece n).subtype).codRestrict _ fun x ↦ X.d_grade x.property)

/-- The corresponding Mathlib cochain complex. -/
abbrev GradedComplex.cochain (X : GradedComplex R) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (X.piece n)) X.componentD (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (X.d_squared x.val))

/-- The Leibniz sign in cochain degree n. -/
def sign (n : ℤ) : ℤ := n.negOnePow

/-- A small dg category, with composition written in the order of multiplication. -/
structure DgCat (R : Type u) [CommRing R] where
  Obj : Type u
  hom : Obj → Obj → GradedComplex R
  id : ∀ a, (hom a a).V
  comp : ∀ {a b c}, (hom b c).V →ₗ[R] (hom a b).V →ₗ[R] (hom a c).V
  id_grade : ∀ a, id a ∈ (hom a a).piece 0
  d_id : ∀ a, (hom a a).d (id a) = 0
  comp_grade : ∀ {a b c p q} {f : (hom b c).V} {g : (hom a b).V},
    f ∈ (hom b c).piece p → g ∈ (hom a b).piece q →
    comp f g ∈ (hom a c).piece (p + q)
  comp_id : ∀ {a b} (f : (hom a b).V), comp f (id a) = f
  id_comp : ∀ {a b} (f : (hom a b).V), comp (id b) f = f
  assoc : ∀ {a b c e} (f : (hom c e).V) (g : (hom b c).V) (h : (hom a b).V),
    comp (comp f g) h = comp f (comp g h)
  leibniz : ∀ {a b c p} {f : (hom b c).V} (g : (hom a b).V),
    f ∈ (hom b c).piece p →
    (hom a c).d (comp f g) =
      comp ((hom b c).d f) g + sign p • comp f ((hom a b).d g)

/-- A degree-zero, differential-preserving linear map. -/
structure ChainMap {R : Type u} [CommRing R] (X Y : GradedComplex R) where
  lin : X.V →ₗ[R] Y.V
  grade : ∀ {p x}, x ∈ X.piece p → lin x ∈ Y.piece p
  comm : ∀ x, Y.d (lin x) = lin (X.d x)

/-- A dg functor on objects and hom complexes. -/
structure DgFunctor {R : Type u} [CommRing R] (C D : DgCat R) where
  obj : C.Obj → D.Obj
  hom : ∀ a b, ChainMap (C.hom a b) (D.hom (obj a) (obj b))
  map_id : ∀ a, (hom a a).lin (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (f : (C.hom b c).V) (g : (C.hom a b).V),
    (hom a c).lin (C.comp f g) = D.comp ((hom b c).lin f) ((hom a b).lin g)

/-- The cochain map obtained by restricting a degree-zero map to each degree. -/
abbrev ChainMap.cochainMap {X Y : GradedComplex R} (f : ChainMap X Y) :
    X.cochain ⟶ Y.cochain :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom ((f.lin.comp (X.piece n).subtype).codRestrict _
      fun x ↦ f.grade x.property))
    (by
      intro n
      dsimp [GradedComplex.cochain]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (f.comm x.val))

/-- Mathlib's quasi-isomorphism property for the underlying cochain map. -/
abbrev QuasiIso {X Y : GradedComplex R} (f : ChainMap X Y) : Prop :=
  _root_.QuasiIso f.cochainMap

/-- An arbitrary right dg module. -/
structure DgModule {R : Type u} [CommRing R] (C : DgCat R) where
  val : C.Obj → GradedComplex R
  act : ∀ {a b}, (val a).V →ₗ[R] (C.hom b a).V →ₗ[R] (val b).V
  act_grade : ∀ {a b p q} {x : (val a).V} {f : (C.hom b a).V},
    x ∈ (val a).piece p → f ∈ (C.hom b a).piece q → act x f ∈ (val b).piece (p + q)
  act_id : ∀ {a} (x : (val a).V), act x (C.id a) = x
  act_assoc : ∀ {a b c} (x : (val a).V) (f : (C.hom b a).V) (g : (C.hom c b).V),
    act (act x f) g = act x (C.comp f g)
  leibniz : ∀ {a b p} {x : (val a).V} (f : (C.hom b a).V), x ∈ (val a).piece p →
    (val b).d (act x f) = act ((val a).d x) f + sign p • act x ((C.hom b a).d f)

/-- Restriction is precomposition. -/
abbrev restrict {R : Type u} [CommRing R] {C D : DgCat R} (F : DgFunctor C D)
    (N : DgModule D) : DgModule C where
  val a := N.val (F.obj a)
  act {a b} := N.act.compl₂ (F.hom b a).lin
  act_grade hx hf := N.act_grade hx ((F.hom _ _).grade hf)
  act_id x := by
    change N.act x ((F.hom _ _).lin (C.id _)) = x
    rw [F.map_id, N.act_id]
  act_assoc x f g := by
    change N.act (N.act x ((F.hom _ _).lin f)) ((F.hom _ _).lin g) =
      N.act x ((F.hom _ _).lin (C.comp f g))
    rw [N.act_assoc, F.map_comp]
  leibniz f hx := by
    change (N.val _).d (N.act _ ((F.hom _ _).lin f)) = _
    rw [N.leibniz _ hx, (F.hom _ _).comm]
    rfl

/-- A homogeneous map of right modules (the degree-n term of the Hom complex). -/
structure ModuleHom {R : Type u} [CommRing R] {C : DgCat R}
    (M N : DgModule C) (n : ℤ) where
  lin : ∀ a, (M.val a).V →ₗ[R] (N.val a).V
  grade : ∀ {a p x}, x ∈ (M.val a).piece p → lin a x ∈ (N.val a).piece (n + p)
  act : ∀ {a b} (x : (M.val a).V) (f : (C.hom b a).V), lin b (M.act x f) = N.act (lin a x) f

variable {R : Type u} [CommRing R] {C D : DgCat R}

/-- The underlying function of the Hom differential in degree n. -/
def homD {M N : DgModule C} {n : ℤ} (f : ModuleHom M N n) (a : C.Obj)
    (x : (M.val a).V) : (N.val a).V :=
  (N.val a).d (f.lin a x) - sign n • f.lin a ((M.val a).d x)

/-- A cycle in the Hom complex. -/
def Closed {M N : DgModule C} {n : ℤ} (f : ModuleHom M N n) : Prop :=
  ∀ a x, homD f a x = 0

/-- A degree-zero module map. The induction property requires the unit to be closed. -/
abbrev UnitMap (F : DgFunctor C D) (M : DgModule C) (N : DgModule D) :=
  ModuleHom M (restrict F N) 0

/-- A degree-zero balanced family of bilinear maps out of the induction generators at d. -/
structure Balanced (F : DgFunctor C D) (M : DgModule C) (d : D.Obj)
    (W : GradedComplex R) where
  lin : ∀ a, (M.val a).V →ₗ[R] (D.hom d (F.obj a)).V →ₗ[R] W.V
  grade : ∀ {a p q} {x : (M.val a).V} {g : (D.hom d (F.obj a)).V},
    x ∈ (M.val a).piece p → g ∈ (D.hom d (F.obj a)).piece q →
    lin a x g ∈ W.piece (p + q)
  balance : ∀ {a b} (x : (M.val a).V) (f : (C.hom b a).V) (g : (D.hom d (F.obj b)).V),
    lin b (M.act x f) g = lin a x (D.comp ((F.hom b a).lin f) g)

/-- The underlying linear maps preserving each homogeneous piece. -/
abbrev GradedLinear (X W : GradedComplex R) :=
  {f : X.V →ₗ[R] W.V // ∀ p x, x ∈ X.piece p → f x ∈ W.piece p}

/-- Pointwise universal property of ordinary enriched induction, with its dg module unit. -/
def IsInduction (F : DgFunctor C D) (M : DgModule C) (N : DgModule D)
    (η : UnitMap F M N) : Prop :=
  Closed η ∧ ∀ (d : D.Obj) (W : GradedComplex R) (β : Balanced F M d W),
    ∃! l : GradedLinear (N.val d) W,
      ∀ a x g, l.val (N.act (a := F.obj a) (b := d) (η.lin a x) g) = β.lin a x g

/-- The map from Hom(M,N) given by postcomposition with a closed degree-zero map
induces isomorphisms on cohomology. -/
def HomQuasiIso {N P : DgModule C} (η : ModuleHom N P 0) (M : DgModule C) : Prop :=
  ∀ n : ℤ,
    (∀ f : ModuleHom M N n, Closed f →
      (∃ h : ModuleHom M P (n - 1), ∀ a x, homD h a x = η.lin a (f.lin a x)) →
      ∃ g : ModuleHom M N (n - 1), ∀ a x, homD g a x = f.lin a x) ∧
    (∀ f : ModuleHom M P n, Closed f →
      ∃ g : ModuleHom M N n, Closed g ∧
        ∃ h : ModuleHom M P (n - 1), ∀ a x,
          homD h a x = f.lin a x - η.lin a (g.lin a x))

/-- Every comparison for ordinary induction is a quasi-isomorphism. -/
def InductionQuasiFullyFaithful (F : DgFunctor C D) : Prop :=
  ∀ (M N : DgModule C) (N' : DgModule D) (η : UnitMap F N N'),
    IsInduction F N N' η → HomQuasiIso η M

/-- A strict isomorphism on hom complexes, as in a full dg subcategory. -/
def FullyFaithful (F : DgFunctor C D) : Prop :=
  ∀ a b, ∃ g : ChainMap (D.hom (F.obj a) (F.obj b)) (C.hom a b),
    Function.LeftInverse g.lin (F.hom a b).lin ∧
    Function.RightInverse g.lin (F.hom a b).lin

/-- The question for quasi-fully faithful functors, and its strict full-embedding case. -/
theorem main :
    (∀ (R : Type u) [CommRing R] (C D : DgCat R) (F : DgFunctor C D),
      Function.Injective F.obj → (∀ a b, QuasiIso (F.hom a b)) →
      InductionQuasiFullyFaithful F) ∧
    (∀ (R : Type u) [CommRing R] (C D : DgCat R) (F : DgFunctor C D),
      Function.Injective F.obj → (∀ a b, Function.Injective (F.hom a b).lin) →
      (∀ a b, QuasiIso (F.hom a b)) → InductionQuasiFullyFaithful F) ∧
    (∀ (R : Type u) [CommRing R] (C D : DgCat R) (F : DgFunctor C D),
      Function.Injective F.obj → FullyFaithful F → InductionQuasiFullyFaithful F) := by
  sorry

end OMA.S_mo_272565
