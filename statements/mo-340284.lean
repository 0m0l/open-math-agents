import Mathlib

namespace OMA.S_mo_340284

open CategoryTheory
open scoped TensorProduct

universe u v w

variable {R : Type u} [CommRing R]

/-- Equality of additive maps out of the differentials can be checked on multiples of dx. -/
def differentialExt {B : Type v} [CommRing B] [Algebra R B]
    {M : Type w} [AddCommGroup M] (f g : Ω[B⁄R] →+ M)
    (h : ∀ (b x : B), f (b • KaehlerDifferential.D R B x) =
      g (b • KaehlerDifferential.D R B x)) : f = g := by
  ext z
  have all : ∀ (z : Ω[B⁄R]), z ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) →
      ∀ b : B, f (b • z) = g (b • z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨x, rfl⟩ := hz; exact fun b => h b x
    | zero => simp
    | add x y _ _ hx hy => intro b; simp [smul_add, hx, hy]
    | smul a x _ hx => intro b; rw [smul_smul]; exact hx (b * a)
  simpa using all z (by simp [KaehlerDifferential.span_range_derivation]) 1

noncomputable def differentialMapWithFormula {B C : CommAlgCat.{v} R} (f : B ⟶ C) :
    {l : Ω[B⁄R] →ₗ[R] Ω[C⁄R] // ∀ b x : B,
      l (b • KaehlerDifferential.D R B x) =
        f.hom b • KaehlerDifferential.D R C (f.hom x)} := by
  let algebraBC : Algebra B C := f.hom.toRingHom.toAlgebra
  letI := algebraBC
  have towerRBC : IsScalarTower R B C := IsScalarTower.of_algHom f.hom
  letI := towerRBC
  let moduleB : Module B Ω[C⁄R] := Module.compHom _ f.hom.toRingHom
  letI := moduleB
  have towerBC : IsScalarTower B C Ω[C⁄R] := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := towerBC
  have towerRB : IsScalarTower R B Ω[C⁄R] := IsScalarTower.to₁₂₄ R B C Ω[C⁄R]
  let d := @Derivation.compAlgebraMap R B C Ω[C⁄R] _ _ _ _ _ _ moduleB _ _
    algebraBC towerRBC towerBC (KaehlerDifferential.D R C)
  let l := @Derivation.liftKaehlerDifferential R B _ _ _ Ω[C⁄R] _ _ moduleB towerRB d
  have compatible : LinearMap.CompatibleSMul Ω[B⁄R] Ω[C⁄R] R B := ⟨fun g r x => by
    rw [← IsScalarTower.algebraMap_smul B r x, map_smul]
    change f.hom (algebraMap R B r) • g x = r • g x
    rw [f.hom.commutes, IsScalarTower.algebraMap_smul]⟩
  refine ⟨@LinearMap.restrictScalars R B Ω[B⁄R] Ω[C⁄R] _ _ _ _ _ _ _ moduleB compatible l, ?_⟩
  intro b x
  have liftD := @Derivation.liftKaehlerDifferential_comp_D R B _ _ _ Ω[C⁄R] _ _ moduleB
    towerRB d x
  calc
    _ = l (b • KaehlerDifferential.D R B x) := rfl
    _ = b • l (KaehlerDifferential.D R B x) := l.map_smul b _
    _ = b • d x := congrArg (fun z => b • z) liftD
    _ = _ := rfl

noncomputable abbrev differentialMap {B C : CommAlgCat.{v} R} (f : B ⟶ C) :
    Ω[B⁄R] →ₗ[R] Ω[C⁄R] :=
  (differentialMapWithFormula f).val

@[simp]
def differentialMap_smul_D {B C : CommAlgCat.{v} R} (f : B ⟶ C) (b x : B) :
    differentialMap f (b • KaehlerDifferential.D R B x) =
      f.hom b • KaehlerDifferential.D R C (f.hom x) :=
  (differentialMapWithFormula f).property b x

noncomputable def differentials (R : Type u) [CommRing R] :
    CommAlgCat.{v} R ⥤ ModuleCat.{v} R where
  obj B := ModuleCat.of R Ω[B⁄R]
  map f := ModuleCat.ofHom (differentialMap f)
  map_id B := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply differentialExt
    intro b x
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply differentialExt
    intro b x
    simp

noncomputable abbrev baseChangedModule {A B : CommAlgCat.{v} R} (e : B ⟶ A) : ModuleCat.{v} A :=
  letI : Algebra B A := e.hom.toRingHom.toAlgebra
  ModuleCat.of A (A ⊗[B] Ω[B⁄R])

noncomputable def baseChangedMapWithFormula {A B C : CommAlgCat.{v} R}
    (e : B ⟶ A) (e' : C ⟶ A) (f : B ⟶ C) (h : f ≫ e' = e) :
    letI : Algebra B A := e.hom.toRingHom.toAlgebra
    letI : Algebra C A := e'.hom.toRingHom.toAlgebra
    {m : baseChangedModule e ⟶ baseChangedModule e' // ∀ (a : A) (x : Ω[B⁄R]),
      m (a ⊗ₜ[B] x) = a ⊗ₜ[C] differentialMap f x} := by
  let algebraBC : Algebra B C := f.hom.toRingHom.toAlgebra
  letI := algebraBC
  letI : Algebra B A := e.hom.toRingHom.toAlgebra
  letI : Algebra C A := e'.hom.toRingHom.toAlgebra
  have towerRBC : IsScalarTower R B C := IsScalarTower.of_algHom f.hom
  letI := towerRBC
  let T := A ⊗[C] Ω[C⁄R]
  let moduleB : Module B T := Module.compHom T e.hom.toRingHom
  letI := moduleB
  have towerBA : IsScalarTower B A T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have towerBC : IsScalarTower B C T := IsScalarTower.of_algebraMap_smul fun b t => by
    change e'.hom (f.hom b) • t = e.hom b • t
    rw [← h]
    rfl
  haveI := towerBC
  have towerRB : IsScalarTower R B T := IsScalarTower.to₁₂₄ R B C T
  let d : Derivation R C T :=
    (TensorProduct.mk C A Ω[C⁄R] 1).compDer (KaehlerDifferential.D R C)
  let dB := @Derivation.compAlgebraMap R B C T _ _ _ _ _ _ moduleB _ _
    algebraBC towerRBC towerBC d
  let l := @Derivation.liftKaehlerDifferential R B _ _ _ T _ _ moduleB towerRB dB
  let m := @LinearMap.liftBaseChange B Ω[B⁄R] T A _ _ _ _ _ _ moduleB _ towerBA l
  refine ⟨ModuleCat.ofHom m, ?_⟩
  intro a x
  let lhs : Ω[B⁄R] →+ T :=
    m.toAddMonoidHom.comp (TensorProduct.mk B A Ω[B⁄R] a).toAddMonoidHom
  let rhs : Ω[B⁄R] →+ T :=
    (TensorProduct.mk C A Ω[C⁄R] a).toAddMonoidHom.comp (differentialMap f).toAddMonoidHom
  change lhs x = rhs x
  apply DFunLike.congr_fun (differentialExt lhs rhs ?_)
  intro b y
  change m (a ⊗ₜ[B] (b • KaehlerDifferential.D R B y)) =
    a ⊗ₜ[C] differentialMap f (b • KaehlerDifferential.D R B y)
  rw [differentialMap_smul_D]
  have liftD := @Derivation.liftKaehlerDifferential_comp_D R B _ _ _ T _ _ moduleB towerRB dB y
  calc
    _ = a • l (b • KaehlerDifferential.D R B y) := rfl
    _ = a • (b • l (KaehlerDifferential.D R B y)) := congrArg (fun z => a • z) (l.map_smul b _)
    _ = a • (b • dB y) := congrArg (fun z => a • (b • z)) liftD
    _ = a • (e.hom b • ((1 : A) ⊗ₜ[C] KaehlerDifferential.D R C (f.hom y))) := rfl
    _ = _ := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      congr 1
      change a * (e.hom b * 1) = e'.hom (f.hom b) * a
      rw [mul_one]
      calc
        a * e.hom b = a * e'.hom (f.hom b) :=
          congrArg (fun g : B ⟶ A => a * g.hom b) h.symm
        _ = _ := mul_comm _ _

noncomputable abbrev baseChangedMap {A B C : CommAlgCat.{v} R}
    (e : B ⟶ A) (e' : C ⟶ A) (f : B ⟶ C) (h : f ≫ e' = e) :
    baseChangedModule e ⟶ baseChangedModule e' :=
  (baseChangedMapWithFormula e e' f h).val

@[simp]
def baseChangedMap_tmul {A B C : CommAlgCat.{v} R}
    (e : B ⟶ A) (e' : C ⟶ A) (f : B ⟶ C) (h : f ≫ e' = e) (a : A) (x : Ω[B⁄R]) :
    letI : Algebra B A := e.hom.toRingHom.toAlgebra
    letI : Algebra C A := e'.hom.toRingHom.toAlgebra
    baseChangedMap e e' f h (a ⊗ₜ[B] x) = a ⊗ₜ[C] differentialMap f x :=
  (baseChangedMapWithFormula e e' f h).property a x

noncomputable def baseChangedDifferentials {A : CommAlgCat.{v} R}
    {P : SimplicialObject (CommAlgCat.{v} R)}
    (ε : P ⟶ (Functor.const _).obj A) : SimplicialObject (ModuleCat.{v} R) :=
  let e (i : SimplexCategoryᵒᵖ) : P.obj i ⟶ A := ε.app i
  have natural {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) : P.map f ≫ e j = e i := by
    calc
      P.map f ≫ e j = e i ≫ 𝟙 A := ε.naturality f
      _ = e i := Category.comp_id (e i)
  (show SimplicialObject (ModuleCat.{v} A) from
    { obj i := baseChangedModule (e i)
      map f := baseChangedMap _ _ (P.map f) (natural f)
      map_id i := by
        letI : Algebra (P.obj i) A := (e i).hom.toRingHom.toAlgebra
        apply ModuleCat.hom_ext
        apply TensorProduct.AlgebraTensorModule.ext
        intro a x
        change baseChangedMap _ _ (P.map (𝟙 i)) _ (a ⊗ₜ x) = a ⊗ₜ x
        rw [baseChangedMap_tmul]
        congr 1
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          (by simp : (differentials R).map (P.map (𝟙 i)) = 𝟙 _)) x
      map_comp {i j k} f g := by
        letI : Algebra (P.obj i) A := (e i).hom.toRingHom.toAlgebra
        letI : Algebra (P.obj j) A := (e j).hom.toRingHom.toAlgebra
        letI : Algebra (P.obj k) A := (e k).hom.toRingHom.toAlgebra
        apply ModuleCat.hom_ext
        apply TensorProduct.AlgebraTensorModule.ext
        intro a x
        change baseChangedMap (e i) (e k) (P.map (f ≫ g)) (natural (f ≫ g))
            (a ⊗ₜ[P.obj i] x) =
          baseChangedMap (e j) (e k) (P.map g) (natural g)
            (baseChangedMap (e i) (e j) (P.map f) (natural f) (a ⊗ₜ[P.obj i] x))
        rw [baseChangedMap_tmul, baseChangedMap_tmul, baseChangedMap_tmul]
        have hm : (differentials R).map (P.map (f ≫ g)) =
            (differentials R).map (P.map f) ≫ (differentials R).map (P.map g) := by
          rw [P.map_comp, Functor.map_comp]
        have hx := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) x
        exact congrArg (TensorProduct.tmul (P.obj k : Type v) a) hx }) ⋙
    ModuleCat.restrictScalars (algebraMap R A)

abbrev underlyingModules (R : Type u) [CommRing R] :
    CommAlgCat.{v} R ⥤ ModuleCat.{v} R :=
  forget₂ (CommAlgCat.{v} R) (AlgCat.{v} R) ⋙ forget₂ (AlgCat.{v} R) (ModuleCat.{v} R)

noncomputable def derivedObject (X : SimplicialObject (ModuleCat.{v} R)) :
    letI := HasDerivedCategory.standard (ModuleCat.{v} R)
    DerivedCategory (ModuleCat.{v} R) :=
  letI := HasDerivedCategory.standard (ModuleCat.{v} R)
  DerivedCategory.Q.obj (((AlgebraicTopology.normalizedMooreComplex _).obj X).extend
    (ComplexShape.embeddingUpIntLE 0))

/--
Comparing definitions of cotangent complex

MathOverflow question by safety stegosaurus.
https://mathoverflow.net/questions/340284

For a commutative ring map R → A and a polynomial resolution P → A, are the
Dold–Kan complexes of the simplicial differentials and their levelwise extension
of scalars to A quasi-isomorphic?

The phrase 'polynomial resolution' is read as in section 2.1 of the cited
paper (https://arxiv.org/pdf/1802.03261) and Liam Keenan's final comment
(https://mathoverflow.net/posts/comments/851986). Each level is a polynomial R-algebra
on an arbitrary set of variables, and the augmentation to constant A is a
weak equivalence. The latter is expressed by a quasi-isomorphism on normalized
chains of the underlying simplicial R-modules, whose homology is the simplicial
homotopy of the underlying additive groups. The final comment identifies the
tensor product as levelwise. The implementation puts A first in each tensor
product by symmetry and restricts scalars from A to R. The question's Dold–Kan
complexes are normalized Moore complexes. As in the cited section's comparison
in D(R), quasi-isomorphic means isomorphic there, with chain degree n placed in
cochain degree −n. The augmentation target is A, as specified in the opening
sentence.

Control. Over F₂ with A = F₂[y], used Pₙ = A[x₀,…,xₙ], with the bar faces
identifying adjacent x variables or sending the last to zero, and augmentation
sending all x variables to zero. Using alternating face complexes, Gaussian
elimination compared source and target homology dimensions and induced map
ranks for the augmentation and for the canonical map on differentials.
All three numbers agreed in degrees 0–2 and homogeneous weights 0–2, assigning
weight one to variables and their differentials. For the differentials,
H₀ had dimension one in weights one and two, and the other tested groups vanished.
-/
theorem main :
    ∀ (R : Type u) [CommRing R] (A : CommAlgCat.{v} R)
      (P : SimplicialObject (CommAlgCat.{v} R)) (ε : P ⟶ (Functor.const _).obj A),
      (∀ i : SimplexCategoryᵒᵖ, ∃ X : Type v, Nonempty (MvPolynomial X R ≃ₐ[R] P.obj i)) →
      QuasiIso ((AlgebraicTopology.normalizedMooreComplex _).map
        (Functor.whiskerRight ε (underlyingModules R))) →
      Nonempty (derivedObject (P ⋙ differentials R) ≅ derivedObject (baseChangedDifferentials ε)) := by
  sorry

end OMA.S_mo_340284
