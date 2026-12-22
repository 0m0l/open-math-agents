import OMAStatements.S_mo_338522

open OMA.S_mo_338522
open CategoryTheory MonoidalCategory MonoidalClosed TensorProduct MulOpposite
open scoped TensorProduct

namespace OMA.P_mo_338522

universe u
variable {R : Type u} [CommRing R]
variable (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]

abbrev T := (ihom.adjunction M).toMonad
abbrev E := Module.End R M
abbrev S := (E M)ᵐᵒᵖ

noncomputable def equiv (X : ModuleCat.{u} R) :
    E M ⊗[R] X ≃ₗ[R] (T M).obj X :=
  show E M ⊗[R] X ≃ₗ[R] (M ⟶ M ⊗ X) from
  rTensorHomEquivHomRTensor R M M X ≪≫ₗ (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M) (N := M ⊗ X)).symm

noncomputable def gen (X : ModuleCat.{u} R) (f : E M) (x : X) : (T M).obj X :=
  equiv M X (f ⊗ₜ[R] x)

@[simp] lemma gen_apply (X : ModuleCat.{u} R) (f : E M) (x : X) (m : M) :
    (show M ⟶ M ⊗ X from gen M X f x) m = f m ⊗ₜ[R] x := by
  change rTensorHomEquivHomRTensor R M M X (f ⊗ₜ[R] x) m = _
  simp

lemma gen_ext {X Y : ModuleCat.{u} R} (a b : (T M).obj X ⟶ Y)
    (h : ∀ f x, a (gen M X f x) = b (gen M X f x)) : a = b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := (equiv M X).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => exact h f x
  | add p q hp hq => simp only [map_add, hp, hq]

@[simp] lemma map_gen {X Y : ModuleCat.{u} R} (a : X ⟶ Y) (f : E M) (x : X) :
    (T M).map a (gen M X f x) = gen M Y f (a x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((show M ⟶ M ⊗ X from gen M X f x) ≫ (M ◁ a)) m = (show M ⟶ M ⊗ Y from gen M Y f (a x)) m
  rw [ModuleCat.comp_apply, gen_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply, gen_apply]

@[simp] lemma unit_gen (X : ModuleCat.{u} R) (x : X) :
    (T M).η.app X x = gen M X 1 x := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change m ⊗ₜ[R] x = (show M ⟶ M ⊗ X from gen M X 1 x) m
  rw [gen_apply]
  rfl

@[simp] lemma mul_gen (X : ModuleCat.{u} R) (f g : E M) (x : X) :
    (T M).μ.app X (gen M ((T M).obj X) f (gen M X g x)) = gen M X (g * f) x := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let ev := (ihom.ev M).app (M ⊗ X)
  change ev ((show M ⟶ M ⊗ (T M).obj X from gen M ((T M).obj X) f (gen M X g x)) m) =
    (show M ⟶ M ⊗ X from gen M X (g * f) x) m
  have h1 := gen_apply M ((T M).obj X) f (gen M X g x) m
  have h2 := gen_apply M X g x (f m)
  have h3 := gen_apply M X (g * f) x m
  have he : ev (f m ⊗ₜ[R] gen M X g x) = (show M ⟶ M ⊗ X from gen M X g x) (f m) := by
    rfl
  exact (congrArg ev h1).trans (he.trans (h2.trans h3.symm))


lemma alg_unit (X : (T M).Algebra) (x : X.A) : X.a (gen M X.A 1 x) = x := by
  rw [← unit_gen]
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp X.unit) x

lemma alg_mul (X : (T M).Algebra) (f g : E M) (x : X.A) :
    X.a (gen M X.A (g * f) x) = X.a (gen M X.A f (X.a (gen M X.A g x))) := by
  have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp X.assoc)
    (gen M ((T M).obj X.A) f (gen M X.A g x))
  change X.a ((T M).μ.app X.A (gen M _ f (gen M _ g x))) = X.a ((T M).map X.a (gen M _ f (gen M _ g x))) at h
  simpa only [mul_gen, map_gen] using h

noncomputable def modInst (X : (T M).Algebra) : Module (S M) X.A where
  smul f x := X.a (gen M X.A f.unop x)
  one_smul x := alg_unit M X x
  mul_smul f g x := alg_mul M X f.unop g.unop x
  smul_zero f := by
    change X.a (gen M X.A f.unop 0) = 0
    simp [gen]
  smul_add f x y := by
    change X.a (gen M X.A f.unop (x + y)) = X.a (gen M X.A f.unop x) + X.a (gen M X.A f.unop y)
    simp [gen, tmul_add]
  zero_smul x := by
    change X.a (gen M X.A 0 x) = 0
    simp [gen]
  add_smul f g x := by
    change X.a (gen M X.A (f.unop + g.unop) x) = X.a (gen M X.A f.unop x) + X.a (gen M X.A g.unop x)
    simp [gen, add_tmul]

noncomputable abbrev Fobj (X : (T M).Algebra) : ModuleCat.{u} (S M) :=
  letI := modInst M X
  ModuleCat.of (S M) X.A

lemma mod_scalar (X : (T M).Algebra) (r : R) (x : X.A) :
    (letI := modInst M X; algebraMap R (S M) r • x) = r • x := by
  change X.a (gen M X.A ((algebraMap R (S M) r).unop) x) = _
  change X.a (gen M X.A (r • (1 : E M)) x) = _
  simp only [gen, ← smul_tmul', map_smul]
  exact congrArg (r • ·) (alg_unit M X x)

noncomputable def F : (T M).Algebra ⥤ ModuleCat.{u} (S M) where
  obj := Fobj M
  map {X Y} g := ConcreteCategory.ofHom (C := ModuleCat (S M)) (X := Fobj M X) (Y := Fobj M Y) {
    toFun := fun x => show Fobj M Y from g.f.hom (show X.A from x)
    map_add' := fun x y => g.f.hom.map_add x y
    map_smul' := fun s x => by
      change g.f (X.a (gen M X.A s.unop x)) = Y.a (gen M Y.A s.unop (g.f x))
      have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp g.h) (gen M X.A s.unop x)
      change Y.a ((T M).map g.f (gen M X.A s.unop x)) = g.f (X.a (gen M X.A s.unop x)) at h
      have hm := map_gen M g.f s.unop (show X.A from x)
      exact h.symm.trans (congrArg Y.a hm) }
  map_id X := by ext x; rfl
  map_comp f g := by ext x; rfl

noncomputable abbrev GobjA (Y : ModuleCat.{u} (S M)) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R (S M))).obj Y

noncomputable def bilinear (Y : ModuleCat.{u} (S M)) :
    E M →ₗ[R] GobjA M Y →ₗ[R] GobjA M Y where
  toFun f := {
    toFun := fun x => op f • x
    map_add' := smul_add _
    map_smul' := fun r x => by
      change op f • (algebraMap R (S M) r • x) = algebraMap R (S M) r • (op f • x)
      rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  map_add' := fun f g => by
    apply LinearMap.ext
    intro x
    exact add_smul (op f) (op g) x
  map_smul' := fun r f => by
    apply LinearMap.ext
    intro x
    change op (r • f) • x = algebraMap R (S M) r • (op f • x)
    rw [← mul_smul, ← Algebra.smul_def]
    rfl

noncomputable def action (Y : ModuleCat.{u} (S M)) :
    (T M).obj (GobjA M Y) ⟶ GobjA M Y :=
  ConcreteCategory.ofHom (C := ModuleCat R) ((TensorProduct.lift (bilinear M Y)).comp (equiv M (GobjA M Y)).symm.toLinearMap)

@[simp] lemma action_gen (Y : ModuleCat.{u} (S M)) (f : E M) (x : GobjA M Y) :
    action M Y (gen M (GobjA M Y) f x) = op f • x := by
  change TensorProduct.lift (bilinear M Y) ((equiv M (GobjA M Y)).symm (equiv M (GobjA M Y) (f ⊗ₜ[R] x))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  rfl

noncomputable def Gobj (Y : ModuleCat.{u} (S M)) : (T M).Algebra where
  A := GobjA M Y
  a := action M Y
  unit := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change action M Y ((T M).η.app (GobjA M Y) x) = x
    rw [unit_gen, action_gen]
    exact one_smul _ _
  assoc := by
    apply gen_ext M
    intro f z
    let e : E M ⊗[R] GobjA M Y ≃ₗ[R] (T M).obj (GobjA M Y) := equiv M _
    let e' : E M ⊗[R] (T M).obj (GobjA M Y) ≃ₗ[R] (T M).obj ((T M).obj (GobjA M Y)) := equiv M _
    let l := (T M).μ.app (GobjA M Y) ≫ action M Y
    let r := (T M).map (action M Y) ≫ action M Y
    obtain ⟨z, rfl⟩ := e.surjective z
    change l (e' (f ⊗ₜ[R] e z)) = r (e' (f ⊗ₜ[R] e z))
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g x =>
      change action M Y ((T M).μ.app (GobjA M Y) (gen M _ f (gen M _ g x))) =
        action M Y ((T M).map (action M Y) (gen M _ f (gen M _ g x)))
      rw [mul_gen, map_gen, action_gen, action_gen, action_gen, ← mul_smul]
      rfl
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]

end OMA.P_mo_338522

open OMA.P_mo_338522 in
theorem OMA.solution : type_of% @OMA.S_mo_338522.main := by
  intro R _ A _ _ _ _
  let M := ModuleCat.of R A
  letI : (F M).Faithful := ⟨fun h => by
    apply Monad.Algebra.Hom.ext
    ext x
    have he := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) (show (Fobj M _) from x)
    exact he⟩
  letI : (F M).Full := ⟨fun {X Y} f => by
    change (Fobj M X ⟶ Fobj M Y) at f
    let k : X.A ⟶ Y.A := ModuleCat.ofHom {
      toFun := fun x => f.hom (show Fobj M X from x)
      map_add' := fun x y => f.hom.map_add x y
      map_smul' := fun r x => by
        have h := f.hom.map_smul (algebraMap R (S M) r) (show Fobj M X from x)
        exact (congrArg f (mod_scalar M X r x)).symm.trans (h.trans (mod_scalar M Y r (f x))) }
    refine ⟨{ f := k, h := ?_ }, ?_⟩
    · apply gen_ext M
      intro g x
      change Y.a ((T M).map k (gen M X.A g x)) = k (X.a (gen M X.A g x))
      rw [map_gen]
      exact (f.hom.map_smul (op g) (show Fobj M X from x)).symm
    · ext x
      rfl⟩
  letI : (F M).EssSurj := ⟨fun Y => by
    refine ⟨Gobj M Y, ⟨?_⟩⟩
    change Fobj M (Gobj M Y) ≅ Y
    refine {
    hom := ConcreteCategory.ofHom (C := ModuleCat (S M)) (X := Fobj M (Gobj M Y)) (Y := Y) {
      toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun s x => action_gen M Y s.unop x }
    inv := ConcreteCategory.ofHom (C := ModuleCat (S M)) (X := Y) (Y := Fobj M (Gobj M Y)) {
      toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun s x => (action_gen M Y s.unop x).symm } }⟩
  letI : (F M).IsEquivalence := {}
  exact ⟨(F M).asEquivalence⟩
