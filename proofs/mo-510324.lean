import OMAStatements.S_mo_510324

/- Crux: For every PID R, fraction field K of R, and associative R-algebra A
finite and free over R, let F be the exact scalar extension functor on the ambient
module-derived categories, restricted to the full subcategory LatticeDerived R A.
For every X Y in LatticeDerived R A and every g : F.obj X ⟶ F.obj Y, there are
s : R with s ≠ 0 and f : X ⟶ Y with F.map f = (algebraMap R K s) • g.
For every X Y in LatticeDerived R A and every f : X ⟶ Y with F.map f = 0,
there is s : R with s ≠ 0 and s • f = 0.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Category TensorProduct
open scoped ModuleCat.Algebra TensorProduct ZeroObject nonZeroDivisors
open OMA.S_mo_510324

universe r u v m n

noncomputable local instance derivedInstance (D : Type*) [Ring D] :
    HasDerivedCategory (ModuleCat D) := HasDerivedCategory.standard _

namespace OMA.FractionProof

section Base

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [Field K] [Algebra R K] [Ring A] [Algebra R A]

noncomputable def representation (M : ModuleCat.{v} A) :
    K ⊗[R] A →ₐ[K] Module.End K (K ⊗[R] M) :=
  AlgHom.liftEquiv R K A _
    ((Module.End.baseChangeHom R K M).comp (Algebra.lsmul R R M))

noncomputable local instance extendModule (M : ModuleCat.{v} A) :
    Module (K ⊗[R] A) (K ⊗[R] M) :=
  Module.compHom _ (representation R K A M).toRingHom

noncomputable abbrev extendObj (M : ModuleCat.{v} A) : ModuleCat (K ⊗[R] A) :=
  ModuleCat.of _ (K ⊗[R] M)

lemma extendObj_tmul_smul (M : ModuleCat.{v} A) (k l : K) (a : A) (m : M) :
    (k ⊗ₜ[R] a) • (l ⊗ₜ[R] m : extendObj R K A M) = (k * l) ⊗ₜ[R] (a • m) := by
  change representation R K A M (k ⊗ₜ[R] a) (l ⊗ₜ[R] m) = _
  rw [representation, AlgHom.liftEquiv_tmul]
  change k • ((Algebra.lsmul R R M a).baseChange K (l ⊗ₜ[R] m)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

noncomputable def extendMap {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    extendObj R K A M ⟶ extendObj R K A N :=
  ModuleCat.ofHom (X := extendObj R K A M) (Y := extendObj R K A N)
    { (f.hom.restrictScalars R).baseChange K with
      map_smul' := fun a x => by
        change ((f.hom.restrictScalars R).baseChange K) (a • x) =
          a • ((f.hom.restrictScalars R).baseChange K) x
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp [add_smul, ha, hb]
        | tmul k a =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp [smul_add, hx, hy]
          | tmul l m =>
            simp only [extendObj_tmul_smul, LinearMap.baseChange_tmul,
              LinearMap.restrictScalars_apply, LinearMap.map_smul] }

@[simp] lemma extendMap_tmul {M N : ModuleCat.{v} A} (f : M ⟶ N) (k : K) (m : M) :
    extendMap R K A f (k ⊗ₜ[R] m) = (k ⊗ₜ[R] f m : extendObj R K A N) := rfl

noncomputable def extend : ModuleCat.{v} A ⥤ ModuleCat (K ⊗[R] A) where
  obj := extendObj R K A
  map := extendMap R K A
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k m => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k m => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

instance : (extend R K A).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((f.hom.restrictScalars R + g.hom.restrictScalars R).baseChange K) x =
      (f.hom.restrictScalars R).baseChange K x + (g.hom.restrictScalars R).baseChange K x
    rw [LinearMap.baseChange_add]
    rfl

lemma extend_exact [IsDomain R] [IsFractionRing R K] (S : ShortComplex (ModuleCat.{v} A))
    (h : S.Exact) : (S.map (extend R K A)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  letI : Module.Flat R K := IsLocalization.flat K R⁰
  exact Module.Flat.lTensor_exact K (f := S.f.hom.restrictScalars R)
    (g := S.g.hom.restrictScalars R) h

lemma extendFinite [IsDomain R] [IsFractionRing R K] :
    PreservesFiniteLimits (extend R K A) ∧ PreservesFiniteColimits (extend R K A) :=
  ((Functor.exact_tfae (extend R K A)).out 1 3).mp (extend_exact R K A)

instance [IsDomain R] [IsFractionRing R K] : PreservesFiniteLimits (extend R K A) :=
  (extendFinite R K A).1

instance [IsDomain R] [IsFractionRing R K] : PreservesFiniteColimits (extend R K A) :=
  (extendFinite R K A).2

lemma extendObj_rsmul (M : ModuleCat.{v} A) (s : R) (x : K ⊗[R] M) :
    (algebraMap R (K ⊗[R] A) s) • x = s • x := by
  rw [IsScalarTower.algebraMap_apply R K (K ⊗[R] A)]
  change (algebraMap R K s ⊗ₜ[R] (1 : A)) • x = _
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k m =>
    rw [extendObj_tmul_smul, one_smul, ← smul_eq_mul, algebraMap_smul,
      TensorProduct.smul_tmul]
    exact TensorProduct.tmul_smul _ _ _
  | add x y hx hy => simp only [smul_add, hx, hy]

instance : (extend R K A).Linear R where
  map_smul := by
    intro M N f s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((s • f.hom.restrictScalars R).baseChange K) x =
      (algebraMap R (K ⊗[R] A) s) • ((f.hom.restrictScalars R).baseChange K x)
    rw [extendObj_rsmul, LinearMap.baseChange_smul]
    rfl

lemma extendObj_ksmul (M : ModuleCat.{v} A) (k : K) (x : K ⊗[R] M) :
    (algebraMap K (K ⊗[R] A) k) • x = k • x := by
  change representation R K A M (algebraMap K (K ⊗[R] A) k) x = _
  rw [(representation R K A M).commutes]
  rfl

noncomputable def asKLinear {M N : ModuleCat.{v} A}
    (g : (extend R K A).obj M ⟶ (extend R K A).obj N) :
    K ⊗[R] M →ₗ[K] K ⊗[R] N where
  toFun := g
  map_add' := g.hom.map_add
  map_smul' k x := by
    change g (k • x) = k • (show K ⊗[R] N from g x)
    rw [← extendObj_ksmul R K A M, ← extendObj_ksmul R K A N]
    exact g.hom.map_smul _ _

lemma tensor_one_injective [IsDomain R] [IsFractionRing R K]
    (N : ModuleCat.{v} A) [Module.Free R N] :
    Function.Injective (TensorProduct.mk R K N 1) := by
  rw [IsLocalizedModule.injective_iff_isRegular (S := R⁰)]
  intro s
  change IsSMulRegular N (s : R)
  exact smul_right_injective (R := R) N (nonZeroDivisors.ne_zero s.property)

lemma extendMap_clear [IsDomain R] [IsFractionRing R K] [IsPrincipalIdealRing R]
    {M N : ModuleCat.{v} A} [Module.Finite R M] [Module.Free R N]
    (g : (extend R K A).obj M ⟶ (extend R K A).obj N) :
    ∃ (s : R⁰) (f : M ⟶ N), (extend R K A).map f = (s : R) • g := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  let η := TensorProduct.mk R K N 1
  let q := (asKLinear R K A g).restrictScalars R ∘ₗ TensorProduct.mk R K M 1
  obtain ⟨h,s,hh⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule R⁰ η q
  have hh' (m : M) : (1 : K) ⊗ₜ[R] h m =
      (s : R) • asKLinear R K A g ((1 : K) ⊗ₜ[R] m) := by
    simpa only [η, q, LinearMap.comp_apply, LinearMap.smul_apply, Submonoid.smul_def,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply] using LinearMap.congr_fun hh m
  have hg (a : A) (m : M) :
      g ((1 : K) ⊗ₜ[R] (a • m)) =
        ((1 : K) ⊗ₜ[R] a) • g ((1 : K) ⊗ₜ[R] m) := by
    have he := extendObj_tmul_smul R K A M 1 1 a m
    rw [one_mul] at he
    rw [← he]
    exact g.hom.map_smul _ _
  have he (a : A) (x : K ⊗[R] N) :
      (s : R) • (((1 : K) ⊗ₜ[R] a) • x) =
        ((1 : K) ⊗ₜ[R] a) • ((s : R) • x) := by
    rw [← extendObj_rsmul R K A N, ← extendObj_rsmul R K A N,
      ← mul_smul, ← mul_smul, Algebra.commutes]
  let f : M ⟶ N := ModuleCat.ofHom
    { h with
      map_smul' := fun a m => by
        apply tensor_one_injective R K A N
        change (1 : K) ⊗ₜ[R] h (a • m) = 1 ⊗ₜ[R] (a • h m)
        calc
          _ = (s : R) • asKLinear R K A g ((1 : K) ⊗ₜ[R] (a • m)) := hh' _
          _ = (s : R) • (((1 : K) ⊗ₜ[R] a) • asKLinear R K A g ((1 : K) ⊗ₜ[R] m)) :=
            congrArg (fun x : K ⊗[R] N => (s : R) • x) (hg a m)
          _ = ((1 : K) ⊗ₜ[R] a) • ((s : R) • asKLinear R K A g ((1 : K) ⊗ₜ[R] m)) :=
            he _ _
          _ = ((1 : K) ⊗ₜ[R] a) • ((1 : K) ⊗ₜ[R] h m) :=
            congrArg (((1 : K) ⊗ₜ[R] a) • ·) (hh' m).symm
          _ = _ := by rw [extendObj_tmul_smul, one_mul] }
  have hf (x : K ⊗[R] M) : asKLinear R K A ((extend R K A).map f) x =
      (s : R) • asKLinear R K A g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    | tmul k m =>
      change k ⊗ₜ[R] h m = _
      have hk {P : ModuleCat.{v} A} (n : P) : k ⊗ₜ[R] n = k • ((1 : K) ⊗ₜ[R] n) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hk, hh', smul_comm k (s : R), hk m, map_smul]
  refine ⟨s, f, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (hf x).trans (extendObj_rsmul R K A N (s : R) (g x)).symm

lemma extendMap_injective [IsDomain R] [IsFractionRing R K]
    {M N : ModuleCat.{v} A} [Module.Free R N] :
    Function.Injective (fun f : M ⟶ N => (extend R K A).map f) := by
  intro f g e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply tensor_one_injective R K A N
  exact congrArg (fun h : (extend R K A).obj M ⟶ (extend R K A).obj N =>
    h ((1 : K) ⊗ₜ[R] x)) e

lemma extendObj_finite [Module.Finite R A] (M : ModuleCat.{v} A)
    [Module.Finite A M] : Module.Finite (K ⊗[R] A) ((extend R K A).obj M) := by
  letI : Module.Finite R M := Module.Finite.trans A M
  let f : K ⊗[R] M →ₗ[K] (extend R K A).obj M :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun k x => (extendObj_ksmul R K A M k x).symm }
  letI : Module.Finite K ((extend R K A).obj M) :=
    Module.Finite.of_surjective f (fun x => ⟨x,rfl⟩)
  exact Module.Finite.of_restrictScalars_finite K (K ⊗[R] A) _

section Derived
variable [IsDomain R] [IsFractionRing R K] [Module.Finite R A]

lemma extendDerived_mem (X : LatticeDerived R A) :
    (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope
      ((extend R K A).mapDerivedCategory.obj X.obj) := by
  let F := (extend R K A).mapDerivedCategory
  let Q := (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope
  letI : (Q.inverseImage F).IsStableUnderRetracts := ⟨fun r hr => Q.prop_of_retract (r.map F) hr⟩
  have h : (DegreeZero A (Lattice R A)).triangEnvelope ≤ Q.inverseImage F := by
    apply ((DegreeZero A (Lattice R A)).triangEnvelope_le_iff (Q := Q.inverseImage F)).mpr
    intro Y hY
    apply (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).le_triangEnvelope
    rcases hY with e | ⟨M,hM,⟨e⟩⟩
    · exact Or.inl (F.map_isZero e)
    · letI : Module.Finite A M := hM.1
      refine Or.inr ⟨(extend R K A).obj M, extendObj_finite R K A M, ⟨?_⟩⟩
      exact ((extend R K A).mapDerivedCategorySingleFunctor 0).symm.app M ≪≫ F.mapIso e
  exact h _ X.property

noncomputable def extendDerived :
    LatticeDerived R A ⥤ FiniteModuleDerived (K ⊗[R] A) :=
  (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope.lift
    ((DegreeZero A (Lattice R A)).triangEnvelope.ι ⋙ (extend R K A).mapDerivedCategory)
    (extendDerived_mem R K A)

noncomputable instance : (extendDerived R K A).CommShift ℤ := by
  unfold extendDerived
  infer_instance

instance : (extendDerived R K A).IsTriangulated := by
  unfold extendDerived
  infer_instance

instance : (extendDerived R K A).Linear R where
  map_smul f s := by
    let P := (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope
    apply P.ι.map_injective
    rw [P.ι.map_smul]
    exact Functor.map_smul (F := (DegreeZero A (Lattice R A)).triangEnvelope.ι ⋙
      (extend R K A).mapDerivedCategory) s f

instance : (extendDerived R K A).Additive where
  map_add := by
    intro X Y f g
    let P := (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope
    apply P.ι.map_injective
    rw [P.ι.map_add]
    exact Functor.map_add (F := (DegreeZero A (Lattice R A)).triangEnvelope.ι ⋙
      (extend R K A).mapDerivedCategory) (f := f) (g := g)

end Derived

section ModuleLift

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [Field K] [Algebra R K] [Ring A] [Algebra R A]

noncomputable abbrev restrictGeneric : ModuleCat (K ⊗[R] A) ⥤ ModuleCat A :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)).toRingHom

local instance genericScalarTower (N : ModuleCat (K ⊗[R] A)) : IsScalarTower R K N :=
  IsScalarTower.of_algebraMap_smul fun s x => by
    change (algebraMap K (K ⊗[R] A) (algebraMap R K s)) • x = (algebraMap R (K ⊗[R] A) s) • x
    rw [IsScalarTower.algebraMap_apply R K (K ⊗[R] A)]

noncomputable def restrictHomR {M : ModuleCat.{v} A} {N : ModuleCat (K ⊗[R] A)}
    (j : M →ₗ[A] (restrictGeneric R K A).obj N) : M →ₗ[R] N where
  toFun := j
  map_add' := j.map_add
  map_smul' s m := by
    change (show N from j (s • m)) = s • (show N from j m)
    rw [← IsScalarTower.algebraMap_smul A s m]
    calc
      _ = (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)
          (algebraMap R A s)) • (show N from j m) := j.map_smul _ _
      _ = _ := by rw [AlgHom.commutes]; rfl

noncomputable def extendLift {M : ModuleCat.{v} A} {N : ModuleCat (K ⊗[R] A)}
    (j : M →ₗ[A] (restrictGeneric R K A).obj N) : (extend R K A).obj M ⟶ N :=
  ModuleCat.ofHom (X := extendObj R K A M)
    { toFun := (restrictHomR R K A j).liftBaseChange K
      map_add' := ((restrictHomR R K A j).liftBaseChange K).map_add
      map_smul' := fun a x => by
        let qK := (restrictHomR R K A j).liftBaseChange K
        change qK (a • x) = a • qK x
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_smul,map_add,ha,hb]
        | tmul k a =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [smul_add,map_add,hx,hy]
          | tmul l m =>
            rw [extendObj_tmul_smul R K A M]
            let z : N := restrictHomR R K A j m
            change (k * l) • restrictHomR R K A j (a • m) = (k ⊗ₜ[R] a) • (l • z)
            have hj : restrictHomR R K A j (a • m) = (1 ⊗ₜ[R] a : K ⊗[R] A) • z :=
              j.map_smul a m
            rw [hj, ← IsScalarTower.algebraMap_smul (K ⊗[R] A) (k * l),
              ← IsScalarTower.algebraMap_smul (K ⊗[R] A) l, ← mul_smul, ← mul_smul]
            change (((k * l) ⊗ₜ[R] (1 : A)) * ((1 : K) ⊗ₜ[R] a)) • z
              = ((k ⊗ₜ[R] a) * (l ⊗ₜ[R] (1 : A))) • z
            simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] }

lemma extendLift_tmul {M : ModuleCat.{v} A} {N : ModuleCat (K ⊗[R] A)}
    (j : M →ₗ[A] (restrictGeneric R K A).obj N) (k : K) (m : M) :
    extendLift R K A j (k ⊗ₜ[R] m) = k • (show N from j m) := rfl

variable [IsDomain R] [IsFractionRing R K]

lemma extendLift_injective {M : ModuleCat.{v} A} {N : ModuleCat (K ⊗[R] A)}
    (j : M →ₗ[A] (restrictGeneric R K A).obj N) (hj : Function.Injective j) :
    Function.Injective (extendLift R K A j) := by
  let qK := (restrictHomR R K A j).liftBaseChange K
  change Function.Injective qK
  apply (injective_iff_map_eq_zero qK).mpr
  intro x hx
  obtain ⟨⟨m,s⟩,hx'⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K M 1) x
  have he : (s : R) • x = 1 ⊗ₜ[R] m := hx'
  have hzq : qK (1 ⊗ₜ[R] m) = 0 := by
    rw [← he,qK.map_smul_of_tower]
    exact smul_eq_zero_of_right _ hx
  have hz : j m = 0 := by
    have he' : qK (1 ⊗ₜ[R] m) = (1 : K) • (show N from j m) := rfl
    rw [he',one_smul] at hzq
    exact hzq
  have hm : m = 0 := hj (hz.trans (map_zero j).symm)
  rw [hm,TensorProduct.tmul_zero,← algebraMap_smul K (s : R)] at he
  exact (smul_right_injective (K ⊗[R] M) (IsLocalization.map_units K s).ne_zero)
    (he.trans (smul_zero _).symm)

lemma lattice_of_generic_embedding [IsPrincipalIdealRing R] [Module.Finite R A]
    {M : ModuleCat.{v} A} {N : ModuleCat (K ⊗[R] A)} (hM : Module.Finite A M)
    (j : M →ₗ[A] (restrictGeneric R K A).obj N) (hj : Function.Injective j) :
    Lattice R A M := by
  letI := hM
  letI : Module.Finite R M := Module.Finite.trans A M
  let f := restrictHomR R K A j
  letI : Module.IsTorsionFree R M := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro s m hsm
    rcases eq_or_ne s 0 with rfl | hn
    · exact Or.inl rfl
    · right
      apply hj
      rw [map_zero j]
      have hz : f (s • m) = 0 := by rw [hsm,f.map_zero]
      rw [f.map_smul, ← algebraMap_smul K s] at hz
      have hns := (IsFractionRing.injective R K).ne hn
      rw [map_zero] at hns
      exact (smul_right_injective N hns) (hz.trans (smul_zero _).symm)
  exact ⟨hM,Module.free_of_finite_type_torsion_free'⟩

lemma lattice_of_embedding [IsPrincipalIdealRing R] {M P : ModuleCat.{v} A}
    (hP : Lattice R A P) [Module.Finite R A] (j : M ⟶ P) (hj : Function.Injective j) :
    Lattice R A M := by
  letI : Module.Finite A P := hP.1
  letI : Module.Free R P := hP.2
  letI : Module.Finite R P := Module.Finite.trans A P
  let jR := j.hom.restrictScalars R
  letI : Module.Finite R M := Module.Finite.of_injective jR hj
  letI : Module.IsTorsionFree R M := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro s m h
    have hz : s • jR m = 0 := by rw [← jR.map_smul,h,jR.map_zero]
    rcases (Module.isTorsionFree_iff_smul_eq_zero.mp (inferInstance : Module.IsTorsionFree R P)) _ _ hz
      with hs | hm
    · exact Or.inl hs
    · exact Or.inr (hj (hm.trans (map_zero j.hom).symm))
  exact ⟨Module.Finite.of_restrictScalars_finite R A M, Module.free_of_finite_type_torsion_free'⟩

end ModuleLift

section Presentations

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
variable [IsFractionRing R K] [Ring A] [Algebra R A] [Module.Finite R A]

lemma extendLift_surjective_of_span {M : ModuleCat.{v} A} {N : ModuleCat (K ⊗[R] A)}
    (j : M →ₗ[A] (restrictGeneric R K A).obj N) {ι : Type*} (g : ι → N)
    (hg : Submodule.span (K ⊗[R] A) (Set.range g) = ⊤)
    (h : ∀ i, ∃ m : M, (show N from j m) = g i) :
    Function.Surjective (extendLift R K A j) := by
  change Function.Surjective (extendLift R K A j).hom
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hg]
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i,rfl⟩
  obtain ⟨m,hm⟩ := h i
  refine ⟨(1 : K) ⊗ₜ[R] m, ?_⟩
  change extendLift R K A j ((1 : K) ⊗ₜ[R] m) = g i
  rw [extendLift_tmul,one_smul,hm]

lemma liftFiniteModule (N : ModuleCat (K ⊗[R] A)) (hN : FiniteModule (K ⊗[R] A) N) :
    ∃ M : ModuleCat.{v} A, Lattice R A M ∧ Nonempty ((extend R K A).obj M ≅ N) := by
  classical
  letI : Module.Finite (K ⊗[R] A) N := hN
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := K ⊗[R] A) (M := N)
  let J := (restrictGeneric R K A).obj N
  let p : (Fin n →₀ A) →ₗ[A] J := Finsupp.linearCombination A (fun i => (show J from g i))
  let M := ModuleCat.of A ((Fin n →₀ A) ⧸ LinearMap.ker p)
  let j : M →ₗ[A] J := (LinearMap.range p).subtype ∘ₗ p.quotKerEquivRange.toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp p.quotKerEquivRange.injective
  have hM : Module.Finite A M := by
    change Module.Finite A ((Fin n →₀ A) ⧸ LinearMap.ker p)
    infer_instance
  have hs : Function.Surjective (extendLift R K A j) := by
    refine extendLift_surjective_of_span R K A j g hg ?_
    intro i
    refine ⟨Submodule.Quotient.mk (Finsupp.single i 1), ?_⟩
    change (show N from (p.quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single i 1)) : J)) = g i
    rw [p.quotKerEquivRange_apply_mk]
    exact (Finsupp.linearCombination_single A (v := fun i => (show J from g i)) 1 i).trans (one_smul A _)
  exact ⟨M, lattice_of_generic_embedding R K A hM j hj,
    ⟨(LinearEquiv.ofBijective (extendLift R K A j).hom
      ⟨extendLift_injective R K A j hj, hs⟩).toModuleIso⟩⟩

set_option maxHeartbeats 500000 in
lemma freeLattice_data [Module.Free R A] (n : ℕ) :
    let P := ModuleCat.of A (Fin n →₀ A)
    Lattice R A P ∧ Projective P ∧ Projective ((extend R K A).obj P) := by
  classical
  let P := ModuleCat.of A (Fin n →₀ A)
  let N := ModuleCat.of (K ⊗[R] A) (Fin n →₀ (K ⊗[R] A))
  let ρ : A →ₐ[R] K ⊗[R] A := Algebra.TensorProduct.includeRight
  let p : P →ₗ[A] (restrictGeneric R K A).obj N :=
    { toFun := Finsupp.mapRange ρ (map_zero ρ)
      map_add' := fun x y => by
        change Finsupp.mapRange ρ (map_zero ρ) (x + y) =
          Finsupp.mapRange ρ (map_zero ρ) x + Finsupp.mapRange ρ (map_zero ρ) y
        ext i
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
        exact map_add ρ (x i) (y i)
      map_smul' := fun a x => by
        change Finsupp.mapRange ρ (map_zero ρ) (a • x) =
          ρ a • Finsupp.mapRange ρ (map_zero ρ) x
        ext i
        simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
        exact map_mul ρ a (x i) }
  have hρ : Function.Injective ρ := by
    change Function.Injective (TensorProduct.mk R K A 1)
    rw [IsLocalizedModule.injective_iff_isRegular (S := R⁰)]
    intro s
    exact smul_right_injective (R := R) A (nonZeroDivisors.ne_zero s.property)
  have hp : Function.Injective p := Finsupp.mapRange_injective ρ (map_zero ρ) hρ
  have hP : Module.Finite A P := by
    change Module.Finite A (Fin n →₀ A)
    infer_instance
  let b : Module.Basis (Fin n) (K ⊗[R] A) N := Finsupp.basisSingleOne
  have hs : Function.Surjective (extendLift R K A p) := by
    refine extendLift_surjective_of_span R K A p b b.span_eq ?_
    intro i
    refine ⟨Finsupp.single i 1, ?_⟩
    change Finsupp.mapRange ρ (map_zero ρ) (Finsupp.single i 1) =
      Finsupp.single i (1 : K ⊗[R] A)
    rw [Finsupp.mapRange_single, map_one]
  let e : (extend R K A).obj P ≅ N :=
    (LinearEquiv.ofBijective (extendLift R K A p).hom
      ⟨extendLift_injective R K A p hp, hs⟩).toModuleIso
  exact ⟨lattice_of_generic_embedding R K A hP p hp,
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis (Fin n) A P),
    Projective.of_iso e.symm (ModuleCat.projective_of_free b)⟩

set_option maxHeartbeats 600000 in
lemma latticePresentation [Module.Free R A] (M : ModuleCat.{v} A) [Module.Finite A M] :
    ∃ (S : ShortComplex (ModuleCat.{v} A)), S.X₃ = M ∧ S.ShortExact ∧
      Lattice R A S.X₁ ∧ Lattice R A S.X₂ ∧
      Projective S.X₂ ∧ Projective ((extend R K A).obj S.X₂) := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let P := ModuleCat.of A (Fin n →₀ A)
  let π : P →ₗ[A] M := Finsupp.linearCombination A g
  have hπ : Function.Surjective π := by
    apply LinearMap.range_eq_top.mp
    change LinearMap.range (Finsupp.linearCombination A g) = ⊤
    rw [Finsupp.range_linearCombination, hg]
  let N := ModuleCat.of A (LinearMap.ker π)
  let i : N ⟶ P := ModuleCat.ofHom (LinearMap.ker π).subtype
  let p : P ⟶ M := ModuleCat.ofHom π
  let S : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk i p (ModuleCat.hom_ext (LinearMap.comp_ker_subtype π))
  have hi : Function.Injective i := Subtype.val_injective
  have he : S.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    change π x = 0 ↔ ∃ y : LinearMap.ker π, (y : P) = x
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨y,hy⟩
      exact (congrArg π hy).symm.trans y.property
  haveI : Mono S.f := (ModuleCat.mono_iff_injective _).2 hi
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective _).2 hπ
  obtain ⟨hP,hProj,hExt⟩ := freeLattice_data R K A n
  exact ⟨S,rfl,⟨he⟩,lattice_of_embedding R A hP i hi,hP,hProj,hExt⟩

end Presentations

end Base

section Calculus

variable (R : Type*) [CommRing R]
variable (D : Type*) [Category* D] [Preadditive D] [Linear R D]

def scalarDenominators : MorphismProperty D :=
  fun X Y f => ∃ (s : R⁰) (e : X ≅ Y), f = (s : R) • e.hom

variable {D}

lemma scalarDenominators_id (X : D) (s : R⁰) :
    scalarDenominators R D ((s : R) • 𝟙 X) :=
  ⟨s, Iso.refl _, rfl⟩

instance : (scalarDenominators R D).HasLeftCalculusOfFractions where
  id_mem X := ⟨1, Iso.refl _, by simp⟩
  comp_mem f g := by
    rintro ⟨s,e,rfl⟩ ⟨t,i,rfl⟩
    exact ⟨s * t, e ≪≫ i, by rw [Linear.comp_smul, Linear.smul_comp, Submonoid.coe_mul, mul_smul, smul_comm]; rfl⟩
  exists_leftFraction {X Y} φ := by
    obtain ⟨s,e,he⟩ := φ.hs
    refine ⟨⟨e.inv ≫ φ.f, (s : R) • 𝟙 _, scalarDenominators_id R _ s⟩, ?_⟩
    rw [he, Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id_assoc, comp_id]
  ext {X' X Y} f g u hu h := by
    obtain ⟨s,e,rfl⟩ := hu
    refine ⟨_, (s : R) • 𝟙 _, scalarDenominators_id R _ s, ?_⟩
    simp only [Linear.smul_comp, ← Linear.comp_smul] at h
    simp only [Linear.comp_smul, comp_id]
    exact (cancel_epi e.hom).mp h

instance : (scalarDenominators R D).RespectsIso :=
  MorphismProperty.RespectsIso.mk _ (by
    rintro X Y Z i f ⟨s,e,rfl⟩
    exact ⟨s, i ≪≫ e, by rw [Linear.comp_smul]; rfl⟩) (by
    rintro X Y Z i f ⟨s,e,rfl⟩
    exact ⟨s, e ≪≫ i, by rw [Linear.smul_comp]; rfl⟩)

lemma scalarDenominators_map {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (G : D ⥤ E) [G.Linear R] :
    scalarDenominators R D ≤ (scalarDenominators R E).inverseImage G := by
  rintro X Y f ⟨s,e,rfl⟩
  exact ⟨s, G.mapIso e, G.map_smul _ _⟩

lemma scalarDenominators_reflect {E : Type*} [Category* E] [Preadditive E] [Linear R E]
    (G : D ⥤ E) [G.Linear R] [G.Full] [G.Faithful] :
    (scalarDenominators R E).inverseImage G ≤ scalarDenominators R D := by
  rintro X Y f ⟨s,e,he⟩
  let i := G.preimageIso e
  exact ⟨s,i,G.map_injective (by simpa [i] using he)⟩

instance {M : Type*} [AddGroup M] [HasShift D M]
    [∀ n : M, (shiftFunctor D n).Linear R] :
    (scalarDenominators R D).IsCompatibleWithShift M where
  condition n := le_antisymm (scalarDenominators_reflect R (shiftFunctor D n))
    (scalarDenominators_map R (shiftFunctor D n))

end Calculus

section Criterion

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
variable [Linear R D] [Linear R E] [Linear K E]

lemma scalarDenominators_inverted (F : D ⥤ E) [F.Linear R]
    (hcompat : ∀ (X Y : E) (r : R) (f : X ⟶ Y),
      r • f = (algebraMap R K r) • f) :
    (scalarDenominators R D).IsInvertedBy F := by
  rintro X Y f ⟨s,e,rfl⟩
  rw [F.map_smul, hcompat]
  let k := algebraMap R K (s : R)
  have hk : k ≠ 0 := (IsLocalization.map_units K s).ne_zero
  refine ⟨⟨k⁻¹ • (F.mapIso e).inv, ?_, ?_⟩⟩
  · change (k • (F.mapIso e).hom) ≫ (k⁻¹ • (F.mapIso e).inv) = _
    rw [Linear.smul_comp, Linear.comp_smul, ← mul_smul, mul_inv_cancel₀ hk, one_smul,
      Iso.hom_inv_id]
  · change (k⁻¹ • (F.mapIso e).inv) ≫ (k • (F.mapIso e).hom) = _
    rw [Linear.smul_comp, Linear.comp_smul, ← mul_smul, inv_mul_cancel₀ hk, one_smul,
      Iso.inv_hom_id]

open MorphismProperty
open MorphismProperty.LeftFraction

lemma scalarLocalization (F : D ⥤ E) [F.Linear R] [F.Additive] [F.EssSurj]
    (hcompat : ∀ (X Y : E) (r : R) (f : X ⟶ Y),
      r • f = (algebraMap R K r) • f)
    (hclear : ∀ (X Y : D) (g : F.obj X ⟶ F.obj Y),
      ∃ (s : R⁰) (f : X ⟶ Y), F.map f = (s : R) • g)
    (hkill : ∀ (X Y : D) (f : X ⟶ Y), F.map f = 0 →
      ∃ (s : R⁰), (s : R) • f = 0) :
    F.IsLocalization (scalarDenominators R D) := by
  let W := scalarDenominators R D
  let hF := scalarDenominators_inverted F hcompat
  let H := LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift F hF
  have hnorm {X Y : D} (z : W.LeftFraction X Y) :
      ∃ (s : R⁰) (f : X ⟶ Y), F.map f = (s : R) • z.map F hF ∧
        LeftFractionRel z (LeftFraction.mk f ((s : R) • 𝟙 Y) (scalarDenominators_id R Y s)) := by
    obtain ⟨s,e,he⟩ := z.hs
    have hs : z.s ≫ e.inv = (s : R) • 𝟙 Y := by simp [he, Linear.smul_comp]
    refine ⟨s, z.f ≫ e.inv, ?_, ⟨Y,e.inv,𝟙 _,?_,by simp,by rw [hs]; exact scalarDenominators_id R Y s⟩⟩
    · rw [F.map_comp, ← z.map_comp_map_s F hF, assoc, ← F.map_comp, hs, F.map_smul,
        F.map_id, Linear.comp_smul, comp_id]
    · simpa using hs
  letI : H.Full := ⟨by
    rintro (X Y : D) (g : F.obj X ⟶ F.obj Y)
    obtain ⟨s,f,hf⟩ := hclear X Y g
    let z : W.LeftFraction X Y :=
      LeftFraction.mk f ((s : R) • 𝟙 Y) (scalarDenominators_id R Y s)
    refine ⟨LeftFraction.Localization.Hom.mk z, ?_⟩
    change z.map F hF = g
    haveI := hF z.s z.hs
    rw [← cancel_mono (F.map z.s), z.map_comp_map_s F hF, hf]
    simp [z, F.map_smul, Linear.comp_smul]⟩
  letI : H.Faithful := ⟨by
    rintro (X Y : D) f g h
    obtain ⟨a,rfl⟩ := LeftFraction.Localization.Hom.mk_surjective f
    obtain ⟨b,rfl⟩ := LeftFraction.Localization.Hom.mk_surjective g
    change a.map F hF = b.map F hF at h
    obtain ⟨s,p,hp,ha⟩ := hnorm a
    obtain ⟨t,q,hq,hb⟩ := hnorm b
    have hz : F.map ((t : R) • p - (s : R) • q) = 0 := by
      rw [F.map_sub, F.map_smul, F.map_smul, hp, hq, h, smul_comm, sub_self]
    obtain ⟨v,hv⟩ := hkill X Y _ hz
    apply Quot.sound
    refine ha.trans (LeftFractionRel.trans ?_ hb.symm)
    refine ⟨Y, ((v * t : R⁰) : R) • 𝟙 _, ((v * s : R⁰) : R) • 𝟙 _, ?_, ?_, ?_⟩
    · simp only [Linear.smul_comp, Linear.comp_smul, id_comp, ← mul_smul,
        Submonoid.coe_mul]
      ring
    · simp only [smul_sub, sub_eq_zero] at hv
      simpa only [Linear.comp_smul, comp_id, Submonoid.coe_mul, mul_smul] using hv
    · simpa only [Linear.smul_comp, Linear.comp_smul, id_comp, ← mul_smul, Submonoid.coe_mul]
        using scalarDenominators_id R Y ((v * t) * s)⟩
  letI : H.EssSurj := ⟨fun Y => ⟨F.objPreimage Y, ⟨F.objObjPreimageIso Y⟩⟩⟩
  letI : H.IsEquivalence := {}
  exact Functor.IsLocalization.of_equivalence_target (LeftFraction.Localization.Q W) W F
    H.asEquivalence (eqToIso (LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac F hF))

end Criterion

section ScalarCompatibility
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
variable [Linear R D] [Linear R E] [Linear K D] [Linear K E]

lemma smulCompatible_of_essSurj (F : D ⥤ E) [F.EssSurj] [F.Linear R] [F.Linear K]
    (h : ∀ (X Y : D) (r : R) (f : X ⟶ Y), r • f = (algebraMap R K r) • f)
    (X Y : E) (r : R) (f : X ⟶ Y) : r • f = (algebraMap R K r) • f := by
  let e := F.objObjPreimageIso X
  have he : r • 𝟙 (F.obj (F.objPreimage X)) =
      (algebraMap R K r) • 𝟙 (F.obj (F.objPreimage X)) := by
    simp only [← F.map_id, ← F.map_smul, h]
  calc
    _ = e.inv ≫ (r • 𝟙 _) ≫ e.hom ≫ f := by simp
    _ = e.inv ≫ ((algebraMap R K r) • 𝟙 _) ≫ e.hom ≫ f := by rw [he]
    _ = _ := by simp

end ScalarCompatibility

section Descent

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable {D₁ D₂ E₁ E₂ : Type*}
variable [Category* D₁] [Category* D₂] [Category* E₁] [Category* E₂]
variable [Preadditive D₁] [Preadditive D₂] [Preadditive E₁] [Preadditive E₂]
variable [Linear R D₁] [Linear R D₂] [Linear R E₁] [Linear R E₂]
variable [Linear K E₁] [Linear K E₂]

lemma fractionFieldLinear (G : E₁ ⥤ E₂) [G.Linear R]
    (h₁ : ∀ (X Y : E₁) (r : R) (f : X ⟶ Y), r • f = (algebraMap R K r) • f)
    (h₂ : ∀ (X Y : E₂) (r : R) (f : X ⟶ Y), r • f = (algebraMap R K r) • f) :
    G.Linear K := by
  constructor
  intro X Y f k
  obtain ⟨⟨a,s⟩, he⟩ := IsLocalization.surj R⁰ k
  have hs : algebraMap R K (s : R) ≠ 0 := (IsLocalization.map_units K s).ne_zero
  have hG (r : R) (g : X ⟶ Y) :
      G.map ((algebraMap R K r) • g) = (algebraMap R K r) • G.map g := by
    rw [← h₁, G.map_smul, h₂]
  apply smul_right_injective _ hs
  change (algebraMap R K (s : R)) • G.map (k • f) =
    (algebraMap R K (s : R)) • (k • G.map f)
  calc
    _ = G.map ((algebraMap R K (s : R)) • (k • f)) := (hG _ _).symm
    _ = G.map ((algebraMap R K a) • f) := by rw [smul_smul, mul_comm, he]
    _ = (algebraMap R K a) • G.map f := hG _ _
    _ = _ := by rw [smul_smul, mul_comm, he]

variable [HasZeroObject D₁] [HasZeroObject D₂] [HasZeroObject E₁] [HasZeroObject E₂]
variable [HasShift D₁ ℤ] [HasShift D₂ ℤ] [HasShift E₁ ℤ] [HasShift E₂ ℤ]
variable [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
variable [∀ n : ℤ, (shiftFunctor E₁ n).Additive] [∀ n : ℤ, (shiftFunctor E₂ n).Additive]
variable [Pretriangulated D₁] [Pretriangulated D₂] [Pretriangulated E₁] [Pretriangulated E₂]
variable [∀ n : ℤ, (shiftFunctor D₁ n).Linear R] [∀ n : ℤ, (shiftFunctor D₂ n).Linear R]

lemma descendEquivalence (L₁ : D₁ ⥤ E₁) (L₂ : D₂ ⥤ E₂)
    [L₁.IsLocalization (scalarDenominators R D₁)] [L₂.IsLocalization (scalarDenominators R D₂)]
    [L₁.Linear R] [L₂.Linear R] [L₁.CommShift ℤ] [L₂.CommShift ℤ]
    [L₁.IsTriangulated] [L₂.IsTriangulated]
    (h₁ : ∀ (X Y : E₁) (r : R) (f : X ⟶ Y), r • f = (algebraMap R K r) • f)
    (h₂ : ∀ (X Y : E₂) (r : R) (f : X ⟶ Y), r • f = (algebraMap R K r) • f)
    (e : D₁ ≌ D₂) [e.functor.Linear R] [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    OMA.S_mo_510324.LinearTriangleEquivalent K E₁ E₂ := by
  let W₁ := scalarDenominators R D₁
  let W₂ := scalarDenominators R D₂
  let Φ : LocalizerMorphism W₁ W₂ := ⟨e.functor, scalarDenominators_map R e.functor⟩
  letI : Φ.IsInduced := ⟨le_antisymm (scalarDenominators_reflect R e.functor)
    (scalarDenominators_map R e.functor)⟩
  letI : Φ.IsLocalizedEquivalence := Φ.isLocalizedEquivalence_of_isInduced
  let G := Φ.localizedFunctor L₁ L₂
  let eG : Φ.functor ⋙ L₂ ≅ L₁ ⋙ G := (Φ.catCommSq L₁ L₂).iso
  letI : Localization.Lifting L₁ W₁ (Φ.functor ⋙ L₂) G := ⟨eG.symm⟩
  letI : G.Linear R :=
    (Localization.functor_linear_iff L₁ W₁ R (Φ.functor ⋙ L₂) G).mp inferInstance
  letI : G.CommShift ℤ := Φ.commShift ℤ L₁ L₂ G eG
  letI : NatTrans.CommShift eG.hom ℤ := Φ.natTransCommShift_hom L₁ L₂ G eG
  letI : L₁.mapArrow.EssSurj := Localization.essSurj_mapArrow L₁ W₁
  exact ⟨G.asEquivalence, fractionFieldLinear G h₁ h₂, (inferInstance : G.CommShift ℤ),
    (show G.IsTriangulated from Functor.isTriangulated_of_precomp_iso eG.symm)⟩

end Descent

section Five

variable {R : Type r} [CommRing R]

def ClearsDenominators {M : Type m} {N : Type n}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : Prop :=
  (∀ y, ∃ (s : R⁰) (x : M), f x = (s : R) • y) ∧
  (∀ x, f x = 0 → ∃ s : R⁰, (s : R) • x = 0)

lemma clearsDenominators_of_exact
    {M₁ M₂ M₃ M₄ M₅ N₁ N₂ N₃ N₄ N₅ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
    [AddCommGroup M₄] [Module R M₄] [AddCommGroup N₄] [Module R N₄]
    [AddCommGroup M₅] [Module R M₅] [AddCommGroup N₅] [Module R N₅]
    (a : M₁ →ₗ[R] M₂) (b : M₂ →ₗ[R] M₃) (c : M₃ →ₗ[R] M₄) (d : M₄ →ₗ[R] M₅)
    (a' : N₁ →ₗ[R] N₂) (b' : N₂ →ₗ[R] N₃) (c' : N₃ →ₗ[R] N₄) (d' : N₄ →ₗ[R] N₅)
    (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂) (f₃ : M₃ →ₗ[R] N₃)
    (f₄ : M₄ →ₗ[R] N₄) (f₅ : M₅ →ₗ[R] N₅)
    (ea : ∀ x, f₂ (a x) = a' (f₁ x)) (eb : ∀ x, f₃ (b x) = b' (f₂ x))
    (ec : ∀ x, f₄ (c x) = c' (f₃ x)) (ed : ∀ x, f₅ (d x) = d' (f₄ x))
    (hab : Function.Exact a b) (hbc : Function.Exact b c) (hcd : Function.Exact c d)
    (hab' : Function.Exact a' b') (hbc' : Function.Exact b' c') (hcd' : Function.Exact c' d')
    (h₁ : ClearsDenominators f₁) (h₂ : ClearsDenominators f₂)
    (h₄ : ClearsDenominators f₄)
    (h₅ : ∀ x, f₅ (d x) = 0 → ∃ s : R⁰, (s : R) • d x = 0) : ClearsDenominators f₃ := by
  constructor
  · intro y
    obtain ⟨s,x,hx⟩ := h₄.1 (c' y)
    have hz : f₅ (d x) = 0 := by
      rw [ed, hx, map_smul, (hcd' (c' y)).2 ⟨y,rfl⟩, smul_zero]
    obtain ⟨t,ht⟩ := h₅ _ hz
    have htx : d ((t : R) • x) = 0 := by rw [map_smul, ht]
    obtain ⟨z,hz⟩ := (hcd _).1 htx
    have hdiff : c' (((t * s : R⁰) : R) • y - f₃ z) = 0 := by
      rw [map_sub, ← ec, hz, map_smul, map_smul, hx, Submonoid.coe_mul, mul_smul, sub_self]
    obtain ⟨w,hw⟩ := (hbc' _).1 hdiff
    obtain ⟨q,v,hv⟩ := h₂.1 w
    refine ⟨q * (t * s), (q : R) • z + b v, ?_⟩
    simp only [map_add, map_smul, eb, hv, hw, smul_sub, Submonoid.coe_mul, mul_smul]
    abel
  · intro x hx
    obtain ⟨s,hs⟩ := h₄.2 (c x) (by rw [ec, hx, map_zero])
    have hs' : c ((s : R) • x) = 0 := by rw [map_smul, hs]
    obtain ⟨z,hz⟩ := (hbc _).1 hs'
    have hz' : b' (f₂ z) = 0 := by rw [← eb, hz, map_smul, hx, smul_zero]
    obtain ⟨w,hw⟩ := (hab' _).1 hz'
    obtain ⟨t,v,hv⟩ := h₁.1 w
    have ht : f₂ ((t : R) • z - a v) = 0 := by
      rw [map_sub, map_smul, ea, hv, map_smul, hw, sub_self]
    obtain ⟨q,hq⟩ := h₂.2 _ ht
    refine ⟨q * (t * s), ?_⟩
    have he : b (((t : R) • z) - a v) = (t : R) • ((s : R) • x) := by
      rw [map_sub, map_smul, hz, (hab (a v)).2 ⟨v,rfl⟩, sub_zero]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_smul, mul_smul, ← he, ← map_smul, hq, map_zero]

end Five

section ClearanceTransport

variable {R : Type*} [CommRing R]

lemma ClearsDenominators.transport
    {M N M' N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    (h : ClearsDenominators f) (a : M ≃ₗ[R] M') (b : N ≃ₗ[R] N')
    (e : ∀ x, g (a x) = b (f x)) : ClearsDenominators g := by
  constructor
  · intro y
    obtain ⟨s,x,hx⟩ := h.1 (b.symm y)
    exact ⟨s,a x,by rw [e,hx,map_smul,LinearEquiv.apply_symm_apply]⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := a.surjective x
    rw [e] at hx
    have hf : f x = 0 := b.injective (hx.trans b.map_zero.symm)
    obtain ⟨s,hs⟩ := h.2 _ hf
    exact ⟨s, by rw [← map_smul, hs, map_zero]⟩

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
variable [Linear R D] [Linear R E]

noncomputable def homEquivOfFullyFaithful (F : D ⥤ E) [F.Linear R] [F.Additive]
    [F.Full] [F.Faithful] (X Y : D) : (X ⟶ Y) ≃ₗ[R] F.obj X ⟶ F.obj Y :=
  LinearEquiv.ofBijective (F.mapLinearMap R) ⟨F.map_injective, F.map_surjective⟩

lemma clearsDenominators_iso (F : D ⥤ E) [F.Linear R] [F.Additive]
    {X Y X' Y' : D} (i : X ≅ X') (j : Y ≅ Y')
    (h : ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y))) :
    ClearsDenominators (F.mapLinearMap R (X := X') (Y := Y')) := by
  refine h.transport (Linear.homCongr R i j) (Linear.homCongr R (F.mapIso i) (F.mapIso j)) ?_
  intro f
  simp only [Functor.coe_mapLinearMap, Linear.homCongr_apply, Functor.map_comp,
    Functor.mapIso_inv, Functor.mapIso_hom]

end ClearanceTransport

section DegreeZeroClearance

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
variable [IsFractionRing R K] [Ring A] [Algebra R A] [Module.Finite R A]

lemma clearsDenominators_module {M N : ModuleCat.{v} A} (hM : Lattice R A M)
    (hN : Lattice R A N) :
    ClearsDenominators ((extend R K A).mapLinearMap R (X := M) (Y := N)) := by
  letI : Module.Finite A M := hM.1
  letI : Module.Finite R M := Module.Finite.trans A M
  letI : Module.Free R N := hN.2
  refine ⟨extendMap_clear R K A, ?_⟩
  intro f hf
  have he : f = 0 := extendMap_injective R K A (hf.trans ((extend R K A).map_zero M N).symm)
  exact ⟨1, by rw [he, smul_zero]⟩

lemma clearsDenominators_degreeZero {M N : ModuleCat.{v} A} (hM : Lattice R A M)
    (hN : Lattice R A N) :
    ClearsDenominators ((extend R K A).mapDerivedCategory.mapLinearMap R
      (X := (DerivedCategory.singleFunctor (ModuleCat.{v} A) 0).obj M)
      (Y := (DerivedCategory.singleFunctor (ModuleCat.{v} A) 0).obj N)) := by
  let F := extend R K A
  let S := DerivedCategory.singleFunctor (ModuleCat.{v} A) 0
  let T := DerivedCategory.singleFunctor (ModuleCat (K ⊗[R] A)) 0
  let i := F.mapDerivedCategorySingleFunctor 0
  refine (clearsDenominators_module R K A hM hN).transport
    (homEquivOfFullyFaithful S M N)
    ((homEquivOfFullyFaithful T (F.obj M) (F.obj N)).trans
      (Linear.homCongr R (i.app M).symm (i.app N).symm)) ?_
  intro f
  change F.mapDerivedCategory.map (S.map f) =
    (i.hom.app M ≫ T.map (F.map f)) ≫ i.inv.app N
  have h := i.hom.naturality f
  change F.mapDerivedCategory.map (S.map f) ≫ i.hom.app N =
    i.hom.app M ≫ T.map (F.map f) at h
  rw [← h, Category.assoc, i.hom_inv_id_app]
  exact (Category.comp_id _).symm

end DegreeZeroClearance

section TriangleClearance

variable {R D E : Type*} [CommRing R] [Category* D] [Category* E]
variable [Preadditive D] [Preadditive E] [Linear R D] [Linear R E]
variable [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
variable [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
variable [Pretriangulated D] [Pretriangulated E]

lemma Triangle.yonedaExactShifted (T : Triangle D) (hT : T ∈ distTriang D) (Y : D) :
    Function.Exact (Linear.leftComp R Y (T.mor₁⟦(1 : ℤ)⟧'))
      (Linear.leftComp R Y T.mor₃) := by
  intro x
  change T.mor₃ ≫ x = 0 ↔ ∃ y, T.mor₁⟦(1 : ℤ)⟧' ≫ y = x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.rotate.yoneda_exact₃ (rot_of_distTriang T hT) x hx
    refine ⟨-y, ?_⟩
    calc
      T.mor₁⟦(1 : ℤ)⟧' ≫ (-y) = (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ y := by
        exact (Preadditive.comp_neg (T.mor₁⟦(1 : ℤ)⟧') y).trans
          (Preadditive.neg_comp (T.mor₁⟦(1 : ℤ)⟧') y).symm
      _ = x := hy.symm
  · rintro ⟨y,rfl⟩
    rw [← Category.assoc, comp_distTriang_mor_zero₃₁ T hT, zero_comp]

lemma Triangle.yonedaExactThird (T : Triangle D) (hT : T ∈ distTriang D) (Y : D) :
    Function.Exact (Linear.leftComp R Y T.mor₃) (Linear.leftComp R Y T.mor₂) := by
  intro x
  change T.mor₂ ≫ x = 0 ↔ ∃ y, T.mor₃ ≫ y = x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.yoneda_exact₃ hT x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    rw [← Category.assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp]

lemma Triangle.yonedaExactSecond (T : Triangle D) (hT : T ∈ distTriang D) (Y : D) :
    Function.Exact (Linear.leftComp R Y T.mor₂) (Linear.leftComp R Y T.mor₁) := by
  intro x
  change T.mor₁ ≫ x = 0 ↔ ∃ y, T.mor₂ ≫ y = x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.yoneda_exact₂ hT x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]

variable (F : D ⥤ E) [F.Linear R] [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

lemma clearsDenominators_yonedaThird (T : Triangle D) (hT : T ∈ distTriang D) (Y : D)
    (h₁ : ClearsDenominators (F.mapLinearMap R (X := T.obj₂⟦(1 : ℤ)⟧) (Y := Y)))
    (h₂ : ClearsDenominators (F.mapLinearMap R (X := T.obj₁⟦(1 : ℤ)⟧) (Y := Y)))
    (h₄ : ClearsDenominators (F.mapLinearMap R (X := T.obj₂) (Y := Y)))
    (h₅ : ∀ x : T.obj₂ ⟶ Y, F.map (T.mor₁ ≫ x) = 0 →
      ∃ s : R⁰, (s : R) • (T.mor₁ ≫ x) = 0) :
    ClearsDenominators (F.mapLinearMap R (X := T.obj₃) (Y := Y)) := by
  let U := F.mapTriangle.obj T
  have hU : U ∈ distTriang E := F.map_distinguished T hT
  let e₁ := (F.commShiftIso (1 : ℤ)).app T.obj₁
  let e₂ := (F.commShiftIso (1 : ℤ)).app T.obj₂
  let b₁ := Linear.homCongr R e₂ (Iso.refl (F.obj Y))
  let b₂ := Linear.homCongr R e₁ (Iso.refl (F.obj Y))
  let f₁ := b₁.toLinearMap.comp (F.mapLinearMap R)
  let f₂ := b₂.toLinearMap.comp (F.mapLinearMap R)
  have h₁' : ClearsDenominators f₁ := h₁.transport (LinearEquiv.refl _ _) b₁ (fun _ => rfl)
  have h₂' : ClearsDenominators f₂ := h₂.transport (LinearEquiv.refl _ _) b₂ (fun _ => rfl)
  refine clearsDenominators_of_exact
    (Linear.leftComp R Y (T.mor₁⟦(1 : ℤ)⟧')) (Linear.leftComp R Y T.mor₃)
    (Linear.leftComp R Y T.mor₂) (Linear.leftComp R Y T.mor₁)
    (Linear.leftComp R (F.obj Y) (U.mor₁⟦(1 : ℤ)⟧')) (Linear.leftComp R (F.obj Y) U.mor₃)
    (Linear.leftComp R (F.obj Y) U.mor₂) (Linear.leftComp R (F.obj Y) U.mor₁)
    f₁ f₂ (F.mapLinearMap R) (F.mapLinearMap R) (F.mapLinearMap R)
    ?_ ?_ ?_ ?_ (Triangle.yonedaExactShifted T hT Y) (Triangle.yonedaExactThird T hT Y)
    (Triangle.yonedaExactSecond T hT Y) (Triangle.yonedaExactShifted U hU _)
    (Triangle.yonedaExactThird U hU _) (Triangle.yonedaExactSecond U hU _)
    h₁' h₂' h₄ h₅
  · intro x
    change (e₁.inv ≫ F.map (T.mor₁⟦(1 : ℤ)⟧' ≫ x)) ≫ 𝟙 _ =
      (F.map T.mor₁)⟦(1 : ℤ)⟧' ≫ ((e₂.inv ≫ F.map x) ≫ 𝟙 _)
    simp only [comp_id, Functor.map_comp, ← assoc]
    exact congrArg (fun f => f ≫ F.map x) (F.commShiftIso_inv_naturality T.mor₁ (1 : ℤ)).symm
  · intro x
    change F.map (T.mor₃ ≫ x) = (F.map T.mor₃ ≫ e₁.hom) ≫ ((e₁.inv ≫ F.map x) ≫ 𝟙 _)
    simp
  · intro x
    exact F.map_comp T.mor₂ x
  · intro x
    exact F.map_comp T.mor₁ x

end TriangleClearance

section ShiftClearance

variable {R D E : Type*} [CommRing R] [Category* D] [Category* E]
variable [Preadditive D] [Preadditive E] [Linear R D] [Linear R E]
variable [HasShift D ℤ] [HasShift E ℤ]
variable [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Linear R] [∀ n : ℤ, (shiftFunctor E n).Linear R]

lemma clearsDenominators_shift (F : D ⥤ E) [F.Linear R] [F.Additive] [F.CommShift ℤ]
    {X Y : D} (n : ℤ)
    (h : ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y))) :
    ClearsDenominators (F.mapLinearMap R (X := X⟦n⟧) (Y := Y⟦n⟧)) := by
  let e := F.commShiftIso n
  refine h.transport (homEquivOfFullyFaithful (shiftFunctor D n) X Y)
    ((homEquivOfFullyFaithful (shiftFunctor E n) (F.obj X) (F.obj Y)).trans
      (Linear.homCongr R (e.app X).symm (e.app Y).symm)) ?_
  intro f
  change F.map (f⟦n⟧') = (e.hom.app X ≫ (F.map f)⟦n⟧') ≫ e.inv.app Y
  rw [← F.commShiftIso_hom_naturality, Category.assoc, e.hom_inv_id_app]
  exact (Category.comp_id _).symm

lemma clearsDenominators_vanish (F : D ⥤ E) [F.Linear R] [F.Additive] {X Y : D}
    (h₁ : ∀ f : X ⟶ Y, f = 0) (h₂ : ∀ f : F.obj X ⟶ F.obj Y, f = 0) :
    ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y)) := by
  refine ⟨fun f => ⟨1, 0, by rw [h₂ f,map_zero,smul_zero]⟩, ?_⟩
  exact fun f _ => ⟨1, by rw [h₁ f,smul_zero]⟩

end ShiftClearance

section EssentialImage

variable {R K D E : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [Category* D] [Category* E] [Preadditive D] [Preadditive E]
variable [Linear R D] [Linear R E] [Linear K E]
variable [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
variable [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
variable [Pretriangulated D] [Pretriangulated E]

lemma essImage_triangulated (F : D ⥤ E) [F.Linear R] [F.Additive]
    [F.CommShift ℤ] [F.IsTriangulated]
    (hcompat : ∀ (X Y : E) (r : R) (f : X ⟶ Y), r • f = (algebraMap R K r) • f)
    (hclear : ∀ (X Y : D) (g : F.obj X ⟶ F.obj Y),
      ∃ (s : R⁰) (f : X ⟶ Y), F.map f = (s : R) • g) :
    F.essImage.IsTriangulated where
  isStableUnderShiftBy n :=
    { le_shift := by
        rintro Y ⟨X, ⟨e⟩⟩
        exact ⟨X⟦n⟧, ⟨(F.commShiftIso n).app _ ≪≫ (shiftFunctor E n).mapIso e⟩⟩ }
  exists_zero := ⟨0, isZero_zero E, ⟨0, ⟨F.mapZeroObject⟩⟩⟩
  toIsTriangulatedClosed₂ := .mk' (by
    rintro T hT ⟨X₁, ⟨e₁⟩⟩ ⟨X₃, ⟨e₃⟩⟩
    obtain ⟨s,h,hh⟩ := hclear X₃ (X₁⟦(1 : ℤ)⟧)
      (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app X₁)
    obtain ⟨X₂, f, g, H⟩ := distinguished_cocone_triangle₂ h
    haveI : IsIso ((s : R) • 𝟙 (F.obj X₃)) := by
      have hi := scalarDenominators_inverted F hcompat ((s : R) • 𝟙 X₃)
        (scalarDenominators_id R X₃ s)
      simpa only [F.map_smul, F.map_id] using hi
    let e := asIso ((s : R) • 𝟙 (F.obj X₃)) ≪≫ e₃
    refine ⟨X₂, ⟨Triangle.π₂.mapIso
      (isoTriangleOfIso₁₃ _ _ (F.map_distinguished _ H) hT e₁ e ?_)⟩⟩
    change (F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app X₁) ≫ e₁.hom⟦(1 : ℤ)⟧' =
      (((s : R) • 𝟙 (F.obj X₃)) ≫ e₃.hom) ≫ T.mor₃
    rw [hh]
    simp only [Linear.smul_comp, id_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp, e₁.inv_hom_id, (shiftFunctor E (1 : ℤ)).map_id, comp_id])

end EssentialImage

section Envelope

variable {R D E : Type*} [CommRing R] [Category* D] [Category* E]
variable [Preadditive D] [Preadditive E] [Linear R D] [Linear R E]
variable [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
variable [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Linear R] [∀ n : ℤ, (shiftFunctor E n).Linear R]
variable [Pretriangulated D] [Pretriangulated E]
variable (F : D ⥤ E) [F.Linear R] [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

lemma clearsDenominators_retractSrc {X X' Y : D} (r : Retract X X')
    (h : ClearsDenominators (F.mapLinearMap R (X := X') (Y := Y))) :
    ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y)) := by
  constructor
  · intro g
    obtain ⟨s,f,hf⟩ := h.1 (F.map r.r ≫ g)
    refine ⟨s,r.i ≫ f,?_⟩
    change F.map (r.i ≫ f) = _
    change F.map f = _ at hf
    rw [F.map_comp,hf,Linear.comp_smul,← assoc,← F.map_comp,r.retract,F.map_id,id_comp]
  · intro f hf
    change F.map f = 0 at hf
    have hz : F.map (r.r ≫ f) = 0 := by rw [F.map_comp,hf,comp_zero]
    obtain ⟨s,hs⟩ := h.2 (r.r ≫ f) hz
    refine ⟨s,?_⟩
    have he := congrArg (fun g => r.i ≫ g) hs
    simpa only [Linear.comp_smul, ← assoc, r.retract, id_comp, comp_zero] using he

def clearSrc (Y : D) : ObjectProperty D :=
  fun X => ∀ n : ℤ, ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y⟦n⟧))

instance (Y : D) : (clearSrc (R := R) F Y).IsStableUnderRetracts where
  of_retract r hy n := clearsDenominators_retractSrc F r (hy n)

instance (Y : D) : (clearSrc (R := R) F Y).IsTriangulated := by
  let P := clearSrc (R := R) F Y
  have hshift (i : ℤ) (X : D) (hX : P X) : P (X⟦i⟧) := by
    intro n
    exact clearsDenominators_iso F (Iso.refl _)
      ((shiftFunctorAdd' D (n - i) i n (by omega)).app Y).symm
      (clearsDenominators_shift F i (hX (n - i)))
  letI : P.IsStableUnderShift ℤ := ⟨fun i => ⟨hshift i⟩⟩
  letI : P.IsTriangulatedClosed₃ := .mk' (by
    intro T hT h₁ h₂ n
    exact clearsDenominators_yonedaThird F T hT _
      (hshift 1 _ h₂ n) (hshift 1 _ h₁ n) (h₂ n) (fun x hx => (h₁ n).2 (T.mor₁ ≫ x) hx))
  have hzero : P 0 := fun n =>
    clearsDenominators_vanish F
      (fun f => (isZero_zero D).eq_of_src f 0)
      (fun f => (F.map_isZero (isZero_zero D)).eq_of_src f 0)
  letI : P.ContainsZero := ⟨0,isZero_zero D,hzero⟩
  letI : P.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  exact {}

end Envelope

section TargetClearance

variable {R D E : Type*} [CommRing R] [Category* D] [Category* E]
variable [Preadditive D] [Preadditive E] [Linear R D] [Linear R E]
variable [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
variable [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Linear R] [∀ n : ℤ, (shiftFunctor E n).Linear R]
variable [Pretriangulated D] [Pretriangulated E]

lemma Triangle.coyonedaExactSecond (T : Triangle D) (hT : T ∈ distTriang D) (X : D) :
    Function.Exact (Linear.rightComp R X T.mor₁) (Linear.rightComp R X T.mor₂) := by
  intro x
  change x ≫ T.mor₂ = 0 ↔ ∃ y, y ≫ T.mor₁ = x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.coyoneda_exact₂ hT x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    rw [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]

lemma Triangle.coyonedaExactThird (T : Triangle D) (hT : T ∈ distTriang D) (X : D) :
    Function.Exact (Linear.rightComp R X T.mor₂) (Linear.rightComp R X T.mor₃) := by
  intro x
  change x ≫ T.mor₃ = 0 ↔ ∃ y, y ≫ T.mor₂ = x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.coyoneda_exact₃ hT x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    rw [Category.assoc, comp_distTriang_mor_zero₂₃ T hT, comp_zero]

lemma Triangle.coyonedaExactShifted (T : Triangle D) (hT : T ∈ distTriang D) (X : D) :
    Function.Exact (Linear.rightComp R X T.mor₃)
      (Linear.rightComp R X (T.mor₁⟦(1 : ℤ)⟧')) := by
  intro x
  change x ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 ↔ ∃ y, y ≫ T.mor₃ = x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := T.coyoneda_exact₁ hT x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    rw [Category.assoc, comp_distTriang_mor_zero₃₁ T hT, comp_zero]

variable (F : D ⥤ E) [F.Linear R] [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

lemma clearsDenominators_coyonedaThird (T : Triangle D) (hT : T ∈ distTriang D) (X : D)
    (h₁ : ClearsDenominators (F.mapLinearMap R (X := X) (Y := T.obj₁)))
    (h₂ : ClearsDenominators (F.mapLinearMap R (X := X) (Y := T.obj₂)))
    (h₄ : ClearsDenominators (F.mapLinearMap R (X := X) (Y := T.obj₁⟦(1 : ℤ)⟧)))
    (h₅ : ClearsDenominators (F.mapLinearMap R (X := X) (Y := T.obj₂⟦(1 : ℤ)⟧))) :
    ClearsDenominators (F.mapLinearMap R (X := X) (Y := T.obj₃)) := by
  let U := F.mapTriangle.obj T
  have hU : U ∈ distTriang E := F.map_distinguished T hT
  let e₁ := (F.commShiftIso (1 : ℤ)).app T.obj₁
  let e₂ := (F.commShiftIso (1 : ℤ)).app T.obj₂
  let b₄ := Linear.homCongr R (Iso.refl (F.obj X)) e₁
  let b₅ := Linear.homCongr R (Iso.refl (F.obj X)) e₂
  let f₄ := b₄.toLinearMap.comp (F.mapLinearMap R)
  let f₅ := b₅.toLinearMap.comp (F.mapLinearMap R)
  have h₄' : ClearsDenominators f₄ := h₄.transport (LinearEquiv.refl _ _) b₄ (fun _ => rfl)
  refine clearsDenominators_of_exact
    (Linear.rightComp R X T.mor₁) (Linear.rightComp R X T.mor₂)
    (Linear.rightComp R X T.mor₃) (Linear.rightComp R X (T.mor₁⟦(1 : ℤ)⟧'))
    (Linear.rightComp R (F.obj X) U.mor₁) (Linear.rightComp R (F.obj X) U.mor₂)
    (Linear.rightComp R (F.obj X) U.mor₃)
    (Linear.rightComp R (F.obj X) (U.mor₁⟦(1 : ℤ)⟧'))
    (F.mapLinearMap R) (F.mapLinearMap R) (F.mapLinearMap R) f₄ f₅
    (fun x => F.map_comp x T.mor₁) (fun x => F.map_comp x T.mor₂) ?_ ?_
    (Triangle.coyonedaExactSecond T hT X) (Triangle.coyonedaExactThird T hT X)
    (Triangle.coyonedaExactShifted T hT X) (Triangle.coyonedaExactSecond U hU _)
    (Triangle.coyonedaExactThird U hU _) (Triangle.coyonedaExactShifted U hU _)
    h₁ h₂ h₄' ?_
  · intro x
    change (𝟙 _ ≫ F.map (x ≫ T.mor₃)) ≫ e₁.hom =
      F.map x ≫ F.map T.mor₃ ≫ e₁.hom
    rw [id_comp, Functor.map_comp, assoc]
  · intro x
    change (𝟙 _ ≫ F.map (x ≫ T.mor₁⟦(1 : ℤ)⟧')) ≫ e₂.hom =
      ((𝟙 _ ≫ F.map x) ≫ e₁.hom) ≫ (F.map T.mor₁)⟦(1 : ℤ)⟧'
    simp only [id_comp, Functor.map_comp, assoc]
    exact congrArg (fun f => F.map x ≫ f) (F.commShiftIso_hom_naturality T.mor₁ (1 : ℤ))
  · intro x hx
    have h : ClearsDenominators f₅ :=
      h₅.transport (LinearEquiv.refl _ _) b₅ (fun _ => rfl)
    exact h.2 _ hx

lemma clearsDenominators_retractTarget {X Y Y' : D} (r : Retract Y Y')
    (h : ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y'))) :
    ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y)) := by
  constructor
  · intro g
    obtain ⟨s,f,hf⟩ := h.1 (g ≫ F.map r.i)
    refine ⟨s,f ≫ r.r,?_⟩
    change F.map (f ≫ r.r) = _
    change F.map f = _ at hf
    rw [F.map_comp,hf,Linear.smul_comp,assoc,← F.map_comp,r.retract,F.map_id,comp_id]
  · intro f hf
    change F.map f = 0 at hf
    have hz : F.map (f ≫ r.i) = 0 := by rw [F.map_comp,hf,zero_comp]
    obtain ⟨s,hs⟩ := h.2 (f ≫ r.i) hz
    refine ⟨s,?_⟩
    have he := congrArg (fun g => g ≫ r.r) hs
    simpa only [Linear.smul_comp, assoc, r.retract, comp_id, zero_comp] using he

def clearTarget (X : D) : ObjectProperty D :=
  fun Y => ∀ n : ℤ, ClearsDenominators (F.mapLinearMap R (X := X⟦n⟧) (Y := Y))

instance (X : D) : (clearTarget (R := R) F X).IsStableUnderRetracts where
  of_retract r hy n := clearsDenominators_retractTarget F r (hy n)

instance (X : D) : (clearTarget (R := R) F X).IsTriangulated := by
  let P := clearTarget (R := R) F X
  have hshift (i : ℤ) (Y : D) (hY : P Y) : P (Y⟦i⟧) := by
    intro n
    exact clearsDenominators_iso F
      ((shiftFunctorAdd' D (n - i) i n (by omega)).app X).symm (Iso.refl _)
      (clearsDenominators_shift F i (hY (n - i)))
  letI : P.IsStableUnderShift ℤ := ⟨fun i => ⟨hshift i⟩⟩
  letI : P.IsTriangulatedClosed₃ := .mk' (by
    intro T hT h₁ h₂ n
    exact clearsDenominators_coyonedaThird F T hT _ (h₁ n) (h₂ n)
      (hshift 1 _ h₁ n) (hshift 1 _ h₂ n))
  have hzero : P 0 := fun n =>
    clearsDenominators_vanish F
      (fun f => (isZero_zero D).eq_of_tgt f 0)
      (fun f => (F.map_isZero (isZero_zero D)).eq_of_tgt f 0)
  letI : P.ContainsZero := ⟨0,isZero_zero D,hzero⟩
  letI : P.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  exact {}

lemma clearsDenominators_triangEnvelope [IsTriangulated D] (P : ObjectProperty D)
    (hP : ∀ X Y, P X → P Y → clearSrc (R := R) F Y X)
    {X Y : D} (hX : P.triangEnvelope X) (hY : P.triangEnvelope Y) :
    ClearsDenominators (F.mapLinearMap R (X := X) (Y := Y)) := by
  have hsrc (Z : D) (hZ : P Z) : clearSrc (R := R) F Z X :=
    (P.triangEnvelope_le_iff.mpr (fun W hW => hP W Z hW hZ)) _ hX
  have htgt : clearTarget (R := R) F X Y := by
    refine (P.triangEnvelope_le_iff.mpr ?_) _ hY
    intro Z hZ n
    refine clearsDenominators_iso F (Iso.refl _)
      ((((shiftFunctorAdd' D (-n) n 0 (by omega)).app Z).symm) ≪≫
        (shiftFunctorZero D ℤ).app Z) (clearsDenominators_shift F n (hsrc Z hZ (-n)))
  exact clearsDenominators_iso F ((shiftFunctorZero D ℤ).app X) (Iso.refl _) (htgt 0)

end TargetClearance

section StalkShift

open DerivedCategory

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

noncomputable def stalkShiftIso (M : D) (i j : ℤ) :
    ((singleFunctor D i).obj M)⟦j⟧ ≅ (singleFunctor D (i - j)).obj M :=
  ((singleFunctors D).shiftIso j (i - j) i (by omega)).app M

lemma stalkHomVanish {P M : D} [Projective P] {n : ℤ} (hn : 0 < n)
    (f : (singleFunctor D 0).obj P ⟶ ((singleFunctor D 0).obj M)⟦n⟧) : f = 0 := by
  let i := (singleFunctorIsoCompQ D 0).app P
  let j := stalkShiftIso M 0 n ≪≫ (singleFunctorIsoCompQ D (0 - n)).app M
  have hz := from_singleFunctor_obj_eq_zero_of_projective (i := 0)
    (L := (CochainComplex.singleFunctor D (0 - n)).obj M) (i.inv ≫ f ≫ j.hom)
    (0 - n) (by omega)
  have he := congrArg (fun g => i.hom ≫ g ≫ j.inv) hz
  simpa using he

lemma stalkHomVanish_of_neg {M N : D} {n : ℤ} (hn : n < 0)
    (f : (singleFunctor D 0).obj M ⟶ ((singleFunctor D 0).obj N)⟦n⟧) : f = 0 := by
  let j := stalkShiftIso N 0 n
  have hz := TStructure.t.zero (f ≫ j.hom) 0 (0 - n) (by omega)
  exact (cancel_mono j.hom).mp (hz.trans (zero_comp).symm)

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
variable [IsFractionRing R K] [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

set_option maxHeartbeats 600000 in
lemma clearsDenominators_stalk_nat (n : ℕ) (M N : ModuleCat.{v} A)
    (hM : Lattice R A M) (hN : Lattice R A N) :
    ClearsDenominators ((extend R K A).mapDerivedCategory.mapLinearMap R
      (X := (singleFunctor (ModuleCat.{v} A) 0).obj M)
      (Y := ((singleFunctor (ModuleCat.{v} A) 0).obj N)⟦(n : ℤ)⟧)) := by
  let F := (extend R K A).mapDerivedCategory
  let S := singleFunctor (ModuleCat.{v} A) 0
  induction n generalizing M with
  | zero =>
    exact clearsDenominators_iso F (Iso.refl _) ((shiftFunctorZero (ModuleDerived A) ℤ).app _).symm
      (clearsDenominators_degreeZero R K A hM hN)
  | succ n ih =>
    letI : Module.Finite A M := hM.1
    obtain ⟨L,rfl,hL,hKer,hFree,hP,hFP⟩ := latticePresentation R K A M
    let Y := (S.obj N)⟦((n + 1 : ℕ) : ℤ)⟧
    have ev : ((S.obj N)⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ Y :=
      ((shiftFunctorAdd' (ModuleDerived A) (n : ℤ) 1 ((n + 1 : ℕ) : ℤ) (by omega)).app _).symm
    have hshift (U : ModuleCat.{v} A) (hU : Lattice R A U) :
        ClearsDenominators (F.mapLinearMap R (X := (S.obj U)⟦(1 : ℤ)⟧) (Y := Y)) :=
      clearsDenominators_iso F (Iso.refl _) ev (clearsDenominators_shift F 1 (ih U hU))
    letI : Projective L.X₂ := hP
    letI : Projective ((extend R K A).obj L.X₂) := hFP
    have hp₀ (f : S.obj L.X₂ ⟶ Y) : f = 0 := stalkHomVanish (by omega) f
    have hp₁ (f : F.obj (S.obj L.X₂) ⟶ F.obj Y) : f = 0 := by
      let i := (extend R K A).mapDerivedCategorySingleFunctor 0
      let e := i.app L.X₂
      let e' := (F.commShiftIso ((n + 1 : ℕ) : ℤ)).app (S.obj N) ≪≫
        (shiftFunctor (ModuleDerived (K ⊗[R] A)) ((n + 1 : ℕ) : ℤ)).mapIso (i.app N)
      have hz : e.inv ≫ f ≫ e'.hom = 0 := stalkHomVanish (n := ((n + 1 : ℕ) : ℤ)) (by omega) (e.inv ≫ f ≫ e'.hom)
      exact (cancel_mono e'.hom).mp ((cancel_epi e.inv).mp (hz.trans (by simp)))
    exact clearsDenominators_yonedaThird F hL.singleTriangle hL.singleTriangle_distinguished Y
      (hshift _ hFree) (hshift _ hKer) (clearsDenominators_vanish F hp₀ hp₁)
      (fun x _ => ⟨1, by
        change (1 : R) • (S.map L.f ≫ x) = 0
        rw [hp₀ x, comp_zero, smul_zero]⟩)

lemma clearsDenominators_stalk (n : ℤ) (M N : ModuleCat.{v} A)
    (hM : Lattice R A M) (hN : Lattice R A N) :
    ClearsDenominators ((extend R K A).mapDerivedCategory.mapLinearMap R
      (X := (singleFunctor (ModuleCat.{v} A) 0).obj M)
      (Y := ((singleFunctor (ModuleCat.{v} A) 0).obj N)⟦n⟧)) := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    exact clearsDenominators_stalk_nat R K A n M N hM hN
  · let F := (extend R K A).mapDerivedCategory
    have hneg : n < 0 := by omega
    refine clearsDenominators_vanish F (stalkHomVanish_of_neg hneg) ?_
    intro f
    let i := (extend R K A).mapDerivedCategorySingleFunctor 0
    let e := i.app M
    let e' := (F.commShiftIso n).app ((singleFunctor (ModuleCat.{v} A) 0).obj N) ≪≫
      (shiftFunctor (ModuleDerived (K ⊗[R] A)) n).mapIso (i.app N)
    have hz : e.inv ≫ f ≫ e'.hom = 0 := stalkHomVanish_of_neg hneg (e.inv ≫ f ≫ e'.hom)
    exact (cancel_mono e'.hom).mp ((cancel_epi e.inv).mp (hz.trans (by simp)))

lemma clearsDenominators_generators (X Y : ModuleDerived A)
    (hX : DegreeZero A (Lattice R A) X) (hY : DegreeZero A (Lattice R A) Y) :
    clearSrc (R := R) (extend R K A).mapDerivedCategory Y X := by
  intro n
  let F := (extend R K A).mapDerivedCategory
  rcases hX with hX | ⟨M,hM,⟨e⟩⟩
  · exact clearsDenominators_vanish F
      (fun f => hX.eq_of_src f 0)
      (fun f => (F.map_isZero hX).eq_of_src f 0)
  rcases hY with hY | ⟨N,hN,⟨i⟩⟩
  · have hz : IsZero (Y⟦n⟧) := (shiftFunctor (ModuleDerived A) n).map_isZero hY
    exact clearsDenominators_vanish F
      (fun f => hz.eq_of_tgt f 0)
      (fun f => (F.map_isZero hz).eq_of_tgt f 0)
  exact clearsDenominators_iso F e ((shiftFunctor (ModuleDerived A) n).mapIso i)
    (clearsDenominators_stalk R K A n M N hM hN)

end StalkShift

section FiniteCohomology

open DerivedCategory

variable {k S : Type*} [Field k] [Ring S] [Algebra k S]

def finiteCohomology (k : Type*) [Field k] [Algebra k S] :
    ObjectProperty (ModuleDerived S) :=
  fun X => ∀ i : ℤ, Module.Finite k ((homologyFunctor (ModuleCat S) i).obj X)

lemma moduleFinite_of_isZero (M : ModuleCat S) (h : IsZero M) : Module.Finite k M := by
  letI : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance

lemma moduleFinite_of_iso {M N : ModuleCat S} (e : M ≅ N) (h : Module.Finite k M) :
    Module.Finite k N := by
  letI := h
  exact Module.Finite.of_surjective (e.hom.hom.restrictScalars k) e.toLinearEquiv.surjective

lemma moduleFinite_of_exact (L : ShortComplex (ModuleCat S)) (hL : L.Exact)
    (h₁ : Module.Finite k L.X₁) (h₃ : Module.Finite k L.X₃) : Module.Finite k L.X₂ := by
  letI := h₁
  letI := h₃
  let f := L.f.hom.restrictScalars k
  let g := L.g.hom.restrictScalars k
  have he : Function.Exact f g := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact L).mp hL
  have hq : Function.Exact f g.rangeRestrict := fun x => by
    change g.rangeRestrict x = 0 ↔ ∃ y, f y = x
    exact ⟨fun h => (he x).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((he x).mpr h)⟩
  exact Module.Finite.of_exact hq g.surjective_rangeRestrict

instance : (finiteCohomology (S := S) k).IsStableUnderRetracts where
  of_retract r h i := by
    let r' := r.map (homologyFunctor (ModuleCat S) i)
    letI := h i
    refine Module.Finite.of_injective (r'.i.hom.restrictScalars k) ?_
    intro x y hxy
    have hcomp (z : _) : r'.r (r'.i z) = z := by
      change (r'.i ≫ r'.r) z = z
      rw [r'.retract]
      rfl
    exact (hcomp x).symm.trans ((congrArg r'.r hxy).trans (hcomp y))

instance : (finiteCohomology (S := S) k).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun i =>
    moduleFinite_of_isZero _ ((homologyFunctor (ModuleCat S) i).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun X h i =>
    moduleFinite_of_iso
      (((homologyFunctor (ModuleCat S) 0).shiftIso n i (i + n) (by omega)).app X).symm
      (h (i + n))⟩
  toIsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ i =>
    moduleFinite_of_exact _ ((homologyFunctor (ModuleCat S) i).map_distinguished_exact T hT)
      (h₁ i) (h₃ i))

instance : (DerivedCategory.TStructure.t (C := ModuleCat S)).bounded.IsStableUnderRetracts where
  of_retract {X Y} r h := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    have hz (i : ℤ) (hi : IsZero ((homologyFunctor (ModuleCat S) i).obj Y)) :
        IsZero ((homologyFunctor (ModuleCat S) i).obj X) := by
      let r' := r.map (homologyFunctor (ModuleCat S) i)
      rw [IsZero.iff_id_eq_zero, ← r'.retract, hi.eq_of_tgt r'.i 0, zero_comp]
    exact ⟨⟨a, (isGE_iff _ _).2 (fun i hi => hz i ((isGE_iff _ _).1 ha i hi))⟩,
      ⟨b, (isLE_iff _ _).2 (fun i hi => hz i ((isLE_iff _ _).1 hb i hi))⟩⟩

lemma degreeZero_boundedFinite [Module.Finite k S] :
    DegreeZero S (FiniteModule S) ≤
      ((DerivedCategory.TStructure.t (C := ModuleCat S)).bounded ⊓ finiteCohomology k) := by
  intro X hX
  rcases hX with hz | ⟨M,hM,⟨e⟩⟩
  · refine ⟨⟨⟨0,(isGE_iff _ _).2 ?_⟩,⟨0,(isLE_iff _ _).2 ?_⟩⟩,?_⟩
    · exact fun i _ => (homologyFunctor (ModuleCat S) i).map_isZero hz
    · exact fun i _ => (homologyFunctor (ModuleCat S) i).map_isZero hz
    · exact fun i => moduleFinite_of_isZero _ ((homologyFunctor (ModuleCat S) i).map_isZero hz)
  · refine ⟨⟨⟨0,DerivedCategory.TStructure.t.isGE_of_iso e 0⟩,
      ⟨0,DerivedCategory.TStructure.t.isLE_of_iso e 0⟩⟩,?_⟩
    intro i
    let Y := (singleFunctor (ModuleCat S) 0).obj M
    let H := homologyFunctor (ModuleCat S) i
    have h : Module.Finite k (H.obj Y) := by
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · exact moduleFinite_of_isZero _ (isZero_of_isGE Y 0 i hi)
      · letI : Module.Finite S M := hM
        have hM' : Module.Finite k M := Module.Finite.trans S M
        exact moduleFinite_of_iso ((singleFunctorCompHomologyFunctorIso (ModuleCat S) 0).app M).symm hM'
      · exact moduleFinite_of_isZero _ (isZero_of_isLE Y 0 i hi)
    exact moduleFinite_of_iso (H.mapIso e) h

lemma truncations_finiteCohomology {X : ModuleDerived S} (hX : finiteCohomology k X) (b : ℤ) :
    finiteCohomology k ((DerivedCategory.TStructure.t.truncLE b).obj X) ∧
      finiteCohomology k ((DerivedCategory.TStructure.t.truncGT b).obj X) := by
  let t := DerivedCategory.TStructure.t (C := ModuleCat S)
  let T := (t.triangleLEGT b).obj X
  have hT : T ∈ distTriang (ModuleDerived S) := t.triangleLEGT_distinguished b X
  let H := homologyFunctor (ModuleCat S) 0
  have h₁ : T.obj₁.IsLE b := inferInstanceAs (t.IsLE ((t.truncLE b).obj X) b)
  have h₃ : T.obj₃.IsGE (b + 1) := inferInstanceAs (t.IsGE ((t.truncGT b).obj X) (b + 1))
  constructor
  · intro i
    change Module.Finite k ((H.shift i).obj T.obj₁)
    by_cases hi : i ≤ b
    · letI : Module.Finite k ((H.shift i).obj T.obj₂) := hX i
      have hz := (isGE_iff _ _).1 h₃ (i - 1) (by omega)
      haveI : Mono ((H.shift i).map T.mor₁) :=
        (H.homologySequence_mono_shift_map_mor₁_iff T hT (i - 1) i (by omega)).mpr
          (hz.eq_of_src _ _)
      have hi' := (ModuleCat.mono_iff_injective ((H.shift i).map T.mor₁)).mp inferInstance
      exact Module.Finite.of_injective (((H.shift i).map T.mor₁).hom.restrictScalars k) hi'
    · exact moduleFinite_of_isZero _ ((isLE_iff _ _).1 h₁ i (by omega))
  · intro i
    change Module.Finite k ((H.shift i).obj T.obj₃)
    by_cases hi : b < i
    · letI : Module.Finite k ((H.shift i).obj T.obj₂) := hX i
      have hz := (isLE_iff _ _).1 h₁ (i + 1) (by omega)
      haveI : Epi ((H.shift i).map T.mor₂) :=
        (H.homologySequence_epi_shift_map_mor₂_iff T hT i (i + 1) rfl).mpr
          (hz.eq_of_tgt _ _)
      have hi' := (ModuleCat.epi_iff_surjective ((H.shift i).map T.mor₂)).mp inferInstance
      exact Module.Finite.of_surjective (((H.shift i).map T.mor₂).hom.restrictScalars k) hi'
    · exact moduleFinite_of_isZero _ ((isGE_iff _ _).1 h₃ i (by omega))

lemma prop_of_boundedFinite (P : ObjectProperty (ModuleDerived S)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : DegreeZero S (FiniteModule S) ≤ P)
    (X : ModuleDerived S) (hX : (DerivedCategory.TStructure.t (C := ModuleCat S)).bounded X)
    (hfin : finiteCohomology k X) : P X := by
  let t := DerivedCategory.TStructure.t (C := ModuleCat S)
  have pure (Y : ModuleDerived S) (a : ℤ) (ha : Y.IsGE a) (hb : Y.IsLE a)
      (hf : finiteCohomology k Y) : P Y := by
    letI := ha
    letI := hb
    obtain ⟨M,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a
    have hm : Module.Finite k M := moduleFinite_of_iso
      ((homologyFunctor (ModuleCat S) a).mapIso e ≪≫
        (singleFunctorCompHomologyFunctorIso (ModuleCat S) a).app M) (hf a)
    letI := hm
    have hM : FiniteModule S M := Module.Finite.of_restrictScalars_finite k S M
    have h₀ := hP _ (Or.inr ⟨M,hM,⟨Iso.refl _⟩⟩)
    let es := ((singleFunctors (ModuleCat S)).shiftIso (-a) a 0 (by omega)).app M
    exact P.prop_of_iso (es ≪≫ e.symm) (P.le_shift (-a) _ h₀)
  have aux (n : ℕ) (Y : ModuleDerived S) (a : ℤ) (ha : Y.IsGE a)
      (hb : Y.IsLE (a + n)) (hf : finiteCohomology k Y) : P Y := by
    induction n generalizing Y with
    | zero => exact pure Y a ha (by simpa using hb) hf
    | succ n ih =>
      let b := a + (n : ℤ)
      let T := (t.triangleLEGT b).obj Y
      letI : Y.IsGE a := ha
      letI : Y.IsLE (b + 1) := by convert hb using 1 <;> dsimp [b] <;> omega
      have hfin' := truncations_finiteCohomology hf b
      exact P.ext_of_isTriangulatedClosed₂ T (t.triangleLEGT_distinguished b Y)
        (ih T.obj₁ (inferInstanceAs (t.IsGE ((t.truncLE b).obj Y) a))
          (inferInstanceAs (t.IsLE ((t.truncLE b).obj Y) b)) hfin'.1)
        (pure T.obj₃ (b + 1) (inferInstanceAs (t.IsGE ((t.truncGT b).obj Y) (b + 1)))
          (inferInstanceAs (t.IsLE ((t.truncGT b).obj Y) (b + 1))) hfin'.2)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hX
  by_cases h : a ≤ b
  · exact aux (b - a).toNat X a ha (by convert hb using 1 <;> omega) hfin
  · letI := ha
    letI := hb
    exact hP X (Or.inl (t.isZero X b a (by omega)))

end FiniteCohomology

section Compatibility

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [Field K] [Algebra R K] [Ring A] [Algebra R A]

lemma moduleSmulCompatible (X Y : ModuleCat (K ⊗[R] A)) (s : R) (f : X ⟶ Y) :
    s • f = (algebraMap R K s) • f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (algebraMap R (K ⊗[R] A) s) • f x =
    (algebraMap K (K ⊗[R] A) (algebraMap R K s)) • f x
  rw [IsScalarTower.algebraMap_apply R K (K ⊗[R] A)]

lemma derivedSmulCompatible (X Y : ModuleDerived (K ⊗[R] A)) (s : R) (f : X ⟶ Y) :
    s • f = (algebraMap R K s) • f := by
  apply smulCompatible_of_essSurj DerivedCategory.Q _ X Y s f
  intro X Y s g
  apply HomologicalComplex.hom_ext
  intro n
  exact moduleSmulCompatible R K A _ _ s (g.f n)

lemma finiteDerivedSmulCompatible (X Y : FiniteModuleDerived (K ⊗[R] A))
    (s : R) (f : X ⟶ Y) : s • f = (algebraMap R K s) • f := by
  let P := (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope
  apply P.ι.map_injective
  rw [P.ι.map_smul, P.ι.map_smul]
  exact derivedSmulCompatible R K A _ _ s (P.ι.map f)

end Compatibility

instance fullSubcategoryShiftLinear {R D : Type*} [CommRing R] [Category* D]
    [Preadditive D] [Linear R D] [HasShift D ℤ] (P : ObjectProperty D)
    [P.IsStableUnderShift ℤ] (n : ℤ) [(shiftFunctor D n).Linear R] :
    (shiftFunctor P.FullSubcategory n).Linear R := by
  let G := shiftFunctor P.FullSubcategory n
  letI : (G ⋙ P.ι).Linear R := Functor.linear_of_iso R (P.ι.commShiftIso n).symm
  constructor
  intro X Y f r
  apply P.ι.map_injective
  rw [P.ι.map_smul]
  exact (G ⋙ P.ι).map_smul r f

section DerivedClearance

variable (R : Type r) (K : Type u) (A : Type v)
variable [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
variable [IsFractionRing R K] [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

lemma extendDerived_clear (X Y : LatticeDerived R A) :
    ClearsDenominators ((extendDerived R K A).mapLinearMap R (X := X) (Y := Y)) := by
  let F := (extend R K A).mapDerivedCategory
  let I := (DegreeZero A (Lattice R A)).triangEnvelope.ι
  let J := (DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))).triangEnvelope.ι
  let e := homEquivOfFullyFaithful (R := R) I X Y
  let e' := homEquivOfFullyFaithful (R := R) J ((extendDerived R K A).obj X)
    ((extendDerived R K A).obj Y)
  have h := clearsDenominators_triangEnvelope F
    (DegreeZero A (Lattice R A)) (clearsDenominators_generators R K A)
    X.property Y.property
  refine h.transport e.symm e'.symm ?_
  intro g
  apply e'.injective
  refine Eq.trans ?_ (e'.apply_symm_apply (F.map g)).symm
  change F.map (I.map (e.symm g)) = F.map g
  exact congrArg F.map (e.apply_symm_apply g)

lemma extendDerived_essSurj : (extendDerived R K A).EssSurj := by
  let P := DegreeZero (K ⊗[R] A) (FiniteModule (K ⊗[R] A))
  let J := P.triangEnvelope.ι
  let L := extendDerived R K A
  let F := L ⋙ J
  have hclear (X Y : LatticeDerived R A) (g : F.obj X ⟶ F.obj Y) :
      ∃ (s : R⁰) (f : X ⟶ Y), F.map f = (s : R) • g := by
    obtain ⟨g', rfl⟩ := J.map_surjective g
    obtain ⟨s, f, hf⟩ := (extendDerived_clear R K A X Y).1 g'
    refine ⟨s, f, ?_⟩
    change L.map f = _ at hf
    change J.map (L.map f) = _
    rw [hf, J.map_smul]
  letI : F.essImage.IsTriangulated := essImage_triangulated F
    (derivedSmulCompatible R K A) hclear
  have hgen : P ≤ F.essImage := by
    intro Z hZ
    rcases hZ with hZ | ⟨N,hN,⟨e⟩⟩
    · exact ⟨0,⟨(F.map_isZero (isZero_zero _)).iso hZ⟩⟩
    · obtain ⟨M,hM,⟨i⟩⟩ := liftFiniteModule R K A N hN
      let S := DerivedCategory.singleFunctor (ModuleCat.{v} A) 0
      let T := DerivedCategory.singleFunctor (ModuleCat (K ⊗[R] A)) 0
      let X : LatticeDerived R A :=
        ⟨S.obj M, (DegreeZero A (Lattice R A)).le_triangEnvelope _ (Or.inr ⟨M,hM,⟨Iso.refl _⟩⟩)⟩
      exact ⟨X,⟨((extend R K A).mapDerivedCategorySingleFunctor 0).app M ≪≫ T.mapIso i ≪≫ e⟩⟩
  have hfinite : P.triangEnvelope ≤
      ((DerivedCategory.TStructure.t (C := ModuleCat (K ⊗[R] A))).bounded ⊓
        finiteCohomology K) := by
    refine le_inf (P.triangEnvelope_le_iff.mpr ?_) (P.triangEnvelope_le_iff.mpr ?_)
    · intro Z hZ
      exact (degreeZero_boundedFinite (k := K) Z hZ).1
    · intro Z hZ
      exact (degreeZero_boundedFinite (k := K) Z hZ).2
  constructor
  intro Y
  have hY := hfinite Y.obj Y.property
  obtain ⟨X,⟨e⟩⟩ := prop_of_boundedFinite F.essImage hgen Y.obj hY.1 hY.2
  exact ⟨X, ⟨J.preimageIso e⟩⟩

end DerivedClearance

end OMA.FractionProof

open OMA.FractionProof

theorem OMA.solution : type_of% @OMA.S_mo_510324.main := by
  intro R K _ _ _ _ _ _ B C _ _ _ _ _ _ _ _ e
  obtain ⟨e, hlin, shift, htri⟩ := e
  letI := hlin
  letI := shift
  letI := htri
  letI := extendDerived_essSurj R K B
  letI := extendDerived_essSurj R K C
  letI : (extendDerived R K B).IsLocalization (scalarDenominators R (LatticeDerived R B)) :=
    scalarLocalization (extendDerived R K B) (finiteDerivedSmulCompatible R K B)
      (fun X Y g => (extendDerived_clear R K B X Y).1 g)
      (fun X Y f hf => (extendDerived_clear R K B X Y).2 f hf)
  letI : (extendDerived R K C).IsLocalization (scalarDenominators R (LatticeDerived R C)) :=
    scalarLocalization (extendDerived R K C) (finiteDerivedSmulCompatible R K C)
      (fun X Y g => (extendDerived_clear R K C X Y).1 g)
      (fun X Y f hf => (extendDerived_clear R K C X Y).2 f hf)
  exact descendEquivalence (extendDerived R K B) (extendDerived R K C)
    (finiteDerivedSmulCompatible R K B) (finiteDerivedSmulCompatible R K C) e
