import Mathlib

/-!
MathOverflow 412833
Source: https://mathoverflow.net/questions/412833/model-structure-on-dg-algebras-over-an-equivariant-fundamental-category
Credit: @asieke

The concrete question: for a finite group `G` and a `G`-space `X`, let
`p : Π_G(X) ⥤ (Orb G)ᵒᵖ` be the category fibred over the orbit category whose fibre over `G/H`
is the fundamental groupoid of the fixed subspace `X^H`.  Does Scull's model structure on
dg-algebra valued functors on `Orb G` left-transfer along `p_!`, the left adjoint of
restriction along `p`?

Reference for the model structure: Laura Scull, "A model category structure for equivariant
algebraic models", Trans. AMS 360 (2008), Theorems 3.1 and 3.2 (and Proposition 2.5 for the
injective systems), https://faculty.fortlewis.edu/Scull_L/model.pdf

Conventions, following that reference.
* `G` is a finite group.
* The dg-algebras are based: they are rational, graded commutative, in non-negative degrees, and
  their degree `0` part is exactly `ℚ`.  In particular the zero algebra is excluded.  The base is
  the projection `A → A⁰ = ℚ`.  It is determined by the grading, and every unital
  degree-preserving algebra map commutes with it.  So neither the base nor its preservation has to
  be recorded separately.
* The systems are covariant functors on `Orb G`.  As `p` lands in `(Orb G)ᵒᵖ`, restriction along `p`
  is restriction along `pᵒᵖ : Π_G(X)ᵒᵖ ⥤ Orb G`, and its values are functors on `Π_G(X)ᵒᵖ`.
  Up to reversing paths in the fibres, `Π_G(X)ᵒᵖ` is tom Dieck's category with its projection to
  `Orb G`.  The functors on `Π_G(X)ᵒᵖ` take values in the same based dg-algebras.
* Weak equivalences are the objectwise cohomology isomorphisms.  Fibrations are the maps that are
  surjective at all objects and in all degrees and whose kernel is an injective system of rational
  vector spaces in each strictly positive degree.  (In degree `0` the kernel is zero.)
* `p_!` is the *left* Kan extension functor along this projection, i.e. the left adjoint of the
  restriction functor `p^*`.  "Left transfer along `p_!`" means that the cofibrations and the weak
  equivalences are created by `p_!`.
-/

open CategoryTheory

noncomputable section

namespace OMA.S_mo_412833

/-! ### Rational commutative differential graded algebras in non-negative degrees -/

/-- A based graded-commutative differential graded `ℚ`-algebra, in non-negative cohomological
degrees, with differential of degree `+1`.  Its degree `0` part is exactly `ℚ`: every element of
degree `0` is a scalar (`connected`), and distinct scalars are distinct (`nontrivial`, which
excludes the zero algebra). -/
structure CDGA where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra ℚ carrier]
  grading : ℕ → Submodule ℚ carrier
  [graded : GradedAlgebra grading]
  d : carrier →ₗ[ℚ] carrier
  d_mem : ∀ (n : ℕ) (a : carrier), a ∈ grading n → d a ∈ grading (n + 1)
  d_d : ∀ a : carrier, d (d a) = 0
  leibniz : ∀ (n : ℕ) (a b : carrier), a ∈ grading n →
    d (a * b) = d a * b + (-1 : ℚ) ^ n • (a * d b)
  comm : ∀ (m n : ℕ) (a b : carrier), a ∈ grading m → b ∈ grading n →
    a * b = (-1 : ℚ) ^ (m * n) • (b * a)
  connected : ∀ a : carrier, a ∈ grading 0 → ∃ q : ℚ, algebraMap ℚ carrier q = a
  nontrivial : Nontrivial carrier

instance (A : CDGA) : Ring A.carrier := A.ring
instance (A : CDGA) : Algebra ℚ A.carrier := A.algebra
instance (A : CDGA) : GradedAlgebra A.grading := A.graded

namespace CDGA

/-- Morphisms: unital algebra maps preserving degrees and commuting with the differentials.  On
degree `0` they are the identity of `ℚ`, so they preserve the bases. -/
structure Hom (A B : CDGA) where
  toAlgHom : A.carrier →ₐ[ℚ] B.carrier
  map_mem : ∀ (n : ℕ) (a : A.carrier), a ∈ A.grading n → toAlgHom a ∈ B.grading n
  map_d : ∀ a : A.carrier, toAlgHom (A.d a) = B.d (toAlgHom a)

instance : Category CDGA where
  Hom := Hom
  id A := ⟨AlgHom.id ℚ A.carrier, fun _ _ h => h, fun _ => rfl⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom,
    fun n a h => g.map_mem n _ (f.map_mem n a h),
    fun a => by simp [f.map_d, g.map_d]⟩

/-- The underlying algebra map of a morphism. -/
def Hom.alg {A B : CDGA} (f : A ⟶ B) : A.carrier →ₐ[ℚ] B.carrier := Hom.toAlgHom f

/-- The degree `n` part, as a functor to rational vector spaces. -/
def degree (n : ℕ) : CDGA ⥤ ModuleCat ℚ where
  obj A := ModuleCat.of ℚ (A.grading n)
  map {A B} f := ModuleCat.ofHom
    ((Hom.alg f).toLinearMap.restrict (p := A.grading n) (q := B.grading n)
      (fun a h => Hom.map_mem f n a h))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Total cohomology `ker d / im d`. -/
abbrev Cohomology (A : CDGA) : Type :=
  LinearMap.ker A.d ⧸ (LinearMap.range A.d).submoduleOf (LinearMap.ker A.d)

/-- The map induced on cocycles. -/
def cocyclesMap {A B : CDGA} (f : A ⟶ B) : LinearMap.ker A.d →ₗ[ℚ] LinearMap.ker B.d :=
  (Hom.alg f).toLinearMap.restrict (fun a h => by
    have h' : A.d a = 0 := h
    change B.d (Hom.toAlgHom f a) = 0
    rw [← Hom.map_d f a, h', map_zero])

/-- The map induced on cohomology. -/
def cohomologyMap {A B : CDGA} (f : A ⟶ B) : Cohomology A →ₗ[ℚ] Cohomology B :=
  Submodule.mapQ _ _ (cocyclesMap f) (by
    rintro ⟨_, _⟩ ⟨c, rfl⟩
    exact ⟨Hom.toAlgHom f c, (Hom.map_d f c).symm⟩)

/-- Quasi-isomorphisms.  (Morphisms preserve degrees, so bijectivity on total cohomology is
bijectivity in every degree.) -/
def IsQuasiIso {A B : CDGA} (f : A ⟶ B) : Prop := Function.Bijective (cohomologyMap f)

end CDGA

/-! ### The orbit category and tom Dieck's fundamental category -/

/-- The orbit category of `G`: the object `⟨H⟩` stands for the orbit `G/H`. -/
structure Orb (G : Type) [Group G] where
  subgroup : Subgroup G

/-- Morphisms `G/H ⟶ G/K` in the orbit category are the `G`-equivariant maps. -/
instance (G : Type) [Group G] : Category (Orb G) where
  Hom H K := (G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)
  id H := MulActionHom.id G
  comp f g := MulActionHom.comp g f

section FixedPoints

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The underlying equivariant map of a morphism of the orbit category. -/
def Orb.toMap {H K : Orb G} (σ : H ⟶ K) : (G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup) := σ

/-- The fixed subspace `X^H`. -/
abbrev Fixed (X : Type) [TopologicalSpace X] [MulAction G X] (H : Subgroup G) : Type :=
  {x : X // ∀ h ∈ H, h • x = x}

/-- The equivariant map `G/K → X`, `gK ↦ g • y`, given by a `K`-fixed point `y`. -/
def orbitMap {K : Subgroup G} (y : Fixed X K) : G ⧸ K → X :=
  Quotient.lift (fun g : G => g • y.1) (by
    intro a b hab
    have h : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    have h2 := y.2 _ h
    change a • y.1 = b • y.1
    rw [mul_smul, inv_smul_eq_iff] at h2
    exact h2.symm)

/-- A morphism `σ : G/H → G/K` acts on fixed points by `X^K → X^H`, `y ↦ g • y` where
`σ (eH) = gK`; this is precomposition with `σ` under `X^K ≅ Map_G(G/K, X)`. -/
def fixedMap [ContinuousConstSMul G X] {H K : Orb G} (σ : H ⟶ K) :
    C(Fixed X K.subgroup, Fixed X H.subgroup) where
  toFun y := ⟨orbitMap y (Orb.toMap σ ((1 : G) : G ⧸ H.subgroup)), by
    intro h hh
    have key : ∀ q : G ⧸ K.subgroup, h • orbitMap y q = orbitMap y (h • q) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g => exact (mul_smul h g y.1).symm
    rw [key, ← map_smul]
    congr 2
    exact QuotientGroup.eq.mpr (by simpa using H.subgroup.inv_mem hh)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Orb.toMap σ ((1 : G) : G ⧸ H.subgroup))
    rw [← hg]
    exact (continuous_const_smul g).comp continuous_subtype_val

end FixedPoints

section Fundamental

variable (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The system of fixed subspaces `G/H ↦ X^H`. -/
def fixedSystem : (Orb G)ᵒᵖ ⥤ TopCat where
  obj H := TopCat.of (Fixed X H.unop.subgroup)
  map σ := TopCat.ofHom (fixedMap σ.unop)
  map_id H := by
    ext y
    exact one_smul G y.1
  map_comp {H K L} σ τ := by
    ext y
    change orbitMap y (Orb.toMap σ.unop (Orb.toMap τ.unop _)) =
      orbitMap (fixedMap σ.unop y) (Orb.toMap τ.unop _)
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (Orb.toMap τ.unop ((1 : G) : G ⧸ L.unop.subgroup))
    rw [← hg]
    have h1 : ((g : G) : G ⧸ K.unop.subgroup) = g • ((1 : G) : G ⧸ K.unop.subgroup) := by
      change _ = ((g * 1 : G) : G ⧸ K.unop.subgroup)
      rw [mul_one]
    have key : ∀ q : G ⧸ H.unop.subgroup, orbitMap y (g • q) = g • orbitMap y q := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H k => exact mul_smul g k y.1
    rw [h1, map_smul, key]
    change _ = orbitMap (fixedMap σ.unop y) (((g * 1 : G)) : G ⧸ K.unop.subgroup)
    rw [mul_one]
    rfl

/-- tom Dieck's fundamental category `Π_G(X)`: the Grothendieck construction of
`G/H ↦ Π(X^H)`, the fundamental groupoid of the fixed subspace. -/
abbrev FundCat : Type :=
  Grothendieck (fixedSystem G X ⋙ FundamentalGroupoid.fundamentalGroupoidFunctor ⋙
    Grpd.forgetToCat)

/-- The projection `p : Π_G(X) ⥤ (Orb G)ᵒᵖ`, regarded as a functor `Π_G(X)ᵒᵖ ⥤ Orb G`. -/
abbrev proj : (FundCat G X)ᵒᵖ ⥤ Orb G := (Grothendieck.forget _).leftOp

/-- The restriction functor `p^*` on dg-algebra valued functors. -/
abbrev restrict : (Orb G ⥤ CDGA) ⥤ ((FundCat G X)ᵒᵖ ⥤ CDGA) :=
  (Functor.whiskeringLeft _ _ _).obj (proj G X)

end Fundamental

/-! ### Scull's model structure and its left transfer -/

section Scull

variable (G : Type) [Group G]

/-- Scull's weak equivalences: objectwise quasi-isomorphisms. -/
def scullWeq : MorphismProperty (Orb G ⥤ CDGA) :=
  fun _ _ f => ∀ H : Orb G, CDGA.IsQuasiIso (f.app H)

/-- Scull's fibrations: objectwise surjections (morphisms preserve degrees, so these are surjective
in every degree) whose kernel is, in every strictly positive degree, an injective object of the
category of functors from the orbit category to rational vector spaces. -/
def scullFib : MorphismProperty (Orb G ⥤ CDGA) :=
  fun _ _ f => (∀ H : Orb G, Function.Surjective (CDGA.Hom.alg (f.app H))) ∧
    ∀ n : ℕ, 0 < n → Injective (Limits.kernel (Functor.whiskerRight f (CDGA.degree n)))

/-- Scull's cofibrations: the left lifting property against the trivial fibrations. -/
def scullCof : MorphismProperty (Orb G ⥤ CDGA) := (scullWeq G ⊓ scullFib G).llp

/-- Scull's model structure left-transfers along `p_!`: the restriction functor `p^*` has a left
adjoint `p_!`, and there is a model structure on dg-algebra valued functors on `Π_G(X)` whose
cofibrations and weak equivalences are exactly the maps sent by `p_!` to cofibrations and weak
equivalences of Scull's model structure. -/
def LeftTransfers (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    Prop :=
  ∃ (L : ((FundCat G X)ᵒᵖ ⥤ CDGA) ⥤ (Orb G ⥤ CDGA)) (_ : L ⊣ restrict G X)
    (T : HomotopicalAlgebra.ModelCategory ((FundCat G X)ᵒᵖ ⥤ CDGA)),
    @HomotopicalAlgebra.cofibrations _ _ T.categoryWithCofibrations =
      (scullCof G).inverseImage L ∧
    @HomotopicalAlgebra.weakEquivalences _ _ T.categoryWithWeakEquivalences =
      (scullWeq G).inverseImage L

end Scull

/-- For every finite group `G` and every `G`-space `X`, Scull's model structure left-transfers
along `p_!`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X], LeftTransfers G X := by
  sorry

end OMA.S_mo_412833
