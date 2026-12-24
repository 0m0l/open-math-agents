import OMAStatements.S_mo_471585

/- Crux: For every commutative Noetherian ring R, ideal J of R, natural
number k, and cochain complex C of R-modules indexed by the natural numbers,
if for every n the module H^n(C) is finite and J^k • H^n(C) is zero, then the
unit C ⟶ Res_R(AdicCompletion J R ⊗[R] C) is a quasi-isomorphism. -/

open CategoryTheory CategoryTheory.Limits ModuleCat OMA.S_mo_471585
open scoped TensorProduct ChangeOfRings

universe u

noncomputable section

private theorem completionUnitIso {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (k : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    (h : (J ^ k • ⊤ : Submodule R M) = ⊥) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj (algebraMap R (AdicCompletion J R))).unit.app M) := by
  letI : IsAdicComplete J M := {
    haus' x hx := by simpa [h, SModEq.bot] using hx k
    prec' f hf := by
      refine ⟨f k, fun n => ?_⟩
      rcases le_total n k with hn | hn
      · exact hf hn
      · have he : f k = f n := by simpa [h, SModEq.bot] using hf hn
        rw [he] }
  rw [ConcreteCategory.isIso_iff_bijective]
  have hc := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian J M
  have hu := AdicCompletion.of_bijective J M
  have hcomp :
      (AdicCompletion.ofTensorProduct J M) ∘
        ((ModuleCat.extendRestrictScalarsAdj (algebraMap R (AdicCompletion J R))).unit.app M) =
      AdicCompletion.of J M := by
    funext x
    change AdicCompletion.ofTensorProduct J M ((1 : AdicCompletion J R) ⊗ₜ[R] x) =
      AdicCompletion.of J M x
    simp
  exact (Function.Bijective.of_comp_iff' hc _).mp (hcomp ▸ hu)

private theorem completionComplexUnit {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (k : ℕ) (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (hfin : ∀ n, Module.Finite R (C.homology n))
    (h : ∀ n, (J ^ k • ⊤ : Submodule R (C.homology n)) = ⊥) :
    QuasiIso ((NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R (AdicCompletion J R))).unit
      (ComplexShape.up ℕ)).app C) := by
  let g := algebraMap R (AdicCompletion J R)
  let F := ModuleCat.extendScalars.{u,u,u} g
  let G := ModuleCat.restrictScalars.{u,u,u} g
  have hg : g.Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  letI : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  letI : G.PreservesHomology :=
    inferInstance
  letI : F.PreservesHomology :=
    inferInstance
  let η := (ModuleCat.extendRestrictScalarsAdj g).unit
  constructor
  intro n
  let S := C.sc n
  letI : Module.Finite R S.homology := hfin n
  have he : IsIso (η.app S.homology) := completionUnitIso J k _ (h n)
  have eq := CategoryTheory.NatTrans.app_homology η S
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (ShortComplex.homologyMap (S.mapNatTrans η))
  rw [← isIso_comp_left_iff (S.mapHomologyIso (𝟭 (ModuleCat.{u} R))).inv,
    ← isIso_comp_right_iff _ (S.mapHomologyIso (F ⋙ G)).hom, Category.assoc, ← eq]
  exact he

section FiniteResolution

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private def finiteCover (M : ModuleCat.{u} R) (h : Module.Finite R M) :
    Σ n : ℕ, { f : ModuleCat.of R (Fin n → R) ⟶ M // Epi f } := by
  classical
  let e := Module.Finite.exists_fin' R M
  exact ⟨e.choose, ⟨ModuleCat.ofHom e.choose_spec.choose,
    (ModuleCat.epi_iff_surjective _).mpr e.choose_spec.choose_spec⟩⟩

private abbrev finiteSyzygy (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    { N : ModuleCat.{u} R // Module.Finite R N } :=
  Nat.rec ⟨M, h⟩ (fun _ N =>
    let p := (finiteCover N.1 N.2).2.1
    ⟨kernel p, Module.Finite.of_surjective (kernelIsoKer p).inv.hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)⟩) n

private abbrev finiteCoverAt (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :=
  finiteCover (finiteSyzygy M h n).1 (finiteSyzygy M h n).2

private abbrev finiteDiff (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :=
  (finiteCoverAt M h (n + 1)).2.1 ≫ kernel.ι (finiteCoverAt M h n).2.1

private abbrev finiteComplex (M : ModuleCat.{u} R) (h : Module.Finite R M) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Fin (finiteCoverAt M h n).1 → R))
    (finiteDiff M h) (fun n => by
        unfold finiteDiff
        rw [Category.assoc, ← Category.assoc (kernel.ι _)]
        erw [kernel.condition (finiteCoverAt M h (n + 1)).2.1]
        simp)

private theorem finiteComplex_d (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    (finiteComplex M h).d (n + 1) n =
      (finiteCoverAt M h (n + 1)).2.1 ≫ kernel.ι (finiteCoverAt M h n).2.1 :=
  ChainComplex.of_d (fun m => ModuleCat.of R (Fin (finiteCoverAt M h m).1 → R))
    (finiteDiff M h) n

private theorem finiteComplex_exact (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    (ShortComplex.mk ((finiteComplex M h).d (n + 1) n)
      (finiteCoverAt M h n).2.1 (by rw [finiteComplex_d, Category.assoc, kernel.condition, comp_zero])).Exact := by
  let p := (finiteCoverAt M h n).2.1
  let q := (finiteCoverAt M h (n + 1)).2.1
  letI : Epi q := (finiteCoverAt M h (n + 1)).2.2
  let α : ShortComplex.mk (q ≫ kernel.ι p) p (by simp) ⟶
      ShortComplex.mk (kernel.ι p) p (by simp) :=
    { τ₁ := q, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have e : ShortComplex.mk ((finiteComplex M h).d (n + 1) n) p
      (by rw [finiteComplex_d, Category.assoc, kernel.condition, comp_zero]) ≅
      ShortComplex.mk (q ≫ kernel.ι p) p (by simp) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by change 𝟙 _ ≫ (q ≫ kernel.ι p) = (finiteComplex M h).d (n + 1) n ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, finiteComplex_d]) (by simp)
  apply (ShortComplex.exact_iff_of_iso e).2
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)

private def finiteResolution (M : ModuleCat.{u} R) (h : Module.Finite R M) :
    ProjectiveResolution M where
  complex := finiteComplex M h
  projective n := by
    change Projective (ModuleCat.of R (Fin (finiteCoverAt M h n).1 → R))
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(finiteCoverAt M h 0).2.1, by rw [finiteComplex_d, Category.assoc, kernel.condition, comp_zero]⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · let p := (finiteCoverAt M h 0).2.1
        letI : Epi p := (finiteCoverAt M h 0).2.2
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨finiteComplex_exact M h 0, inferInstance⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · rfl
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
        let p := (finiteCoverAt M h n).2.1
        let q := (finiteCoverAt M h (n + 1)).2.1
        letI : Mono (kernel.ι p) := inferInstance
        let α : ShortComplex.mk ((finiteComplex M h).d (n + 2) (n + 1)) q
            (by rw [finiteComplex_d, Category.assoc, kernel.condition, comp_zero]) ⟶
            (finiteComplex M h).sc' (n + 2) (n + 1) n :=
          { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι p
            comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
            comm₂₃ := by
              change 𝟙 _ ≫ (finiteComplex M h).d (n + 1) n = q ≫ kernel.ι p
              rw [Category.id_comp, finiteComplex_d] }
        letI : Epi α.τ₁ := by change Epi (𝟙 _); infer_instance
        letI : IsIso α.τ₂ := by change IsIso (𝟙 _); infer_instance
        letI : Mono α.τ₃ := by change Mono (kernel.ι p); infer_instance
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
          (finiteComplex_exact M h (n + 1))
      · apply ChainComplex.exactAt_succ_single_obj⟩

private theorem finiteResolution_free (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    Module.Free R ((finiteResolution M h).complex.X n) := by
  change Module.Free R (Fin (finiteCoverAt M h n).1 → R)
  infer_instance

private theorem finiteResolution_finite (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    Module.Finite R ((finiteResolution M h).complex.X n) := by
  change Module.Finite R (Fin (finiteCoverAt M h n).1 → R)
  infer_instance

end FiniteResolution

variable {R S : Type u} [CommRing R] [CommRing S]

private abbrev dual {T : Type u} [CommRing T]
    (K : ChainComplex (ModuleCat.{u} T) ℕ) :=
  K.linearYonedaObj T (ModuleCat.of T T)

private def dualMap {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L : ChainComplex D ℕ} (Y : D) (f : K ⟶ L) :
    L.linearYonedaObj T Y ⟶ K.linearYonedaObj T Y :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda T D).obj Y).rightOp.mapHomologicalComplex _).map f).op

private theorem dualMap_f_apply {T D : Type*} [CommRing T] [Category D] [Abelian D]
    [Linear T D] {K L : ChainComplex D ℕ} (Y : D) (f : K ⟶ L) (n : ℕ)
    (a : L.X n ⟶ Y) :
    (dualMap (T := T) Y f).f n a = f.f n ≫ a := rfl

private def dualHomotopy {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L : ChainComplex D ℕ} (Y : D) {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (dualMap (T := T) Y f) (dualMap (T := T) Y g) :=
  (((linearYoneda T D).obj Y).rightOp.mapHomotopy h).unop

private theorem dualMap_comp {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L M : ChainComplex D ℕ} (Y : D) (f : K ⟶ L) (g : L ⟶ M) :
    dualMap (T := T) Y (f ≫ g) = dualMap (T := T) Y g ≫ dualMap (T := T) Y f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (f.f n ≫ g.f n) ≫ a = f.f n ≫ (g.f n ≫ a)
  exact Category.assoc _ _ _

private theorem dualMap_id {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    (K : ChainComplex D ℕ) (Y : D) :
    dualMap (T := T) Y (𝟙 K) = 𝟙 (K.linearYonedaObj T Y) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change 𝟙 _ ≫ a = a
  exact Category.id_comp _

private def dualHomotopyEquiv {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L : ChainComplex D ℕ} (Y : D) (e : HomotopyEquiv K L) :
    HomotopyEquiv (L.linearYonedaObj T Y) (K.linearYonedaObj T Y) where
  hom := dualMap (T := T) Y e.hom
  inv := dualMap (T := T) Y e.inv
  homotopyHomInvId := by
    rw [← dualMap_comp, ← dualMap_id L Y]
    exact dualHomotopy (T := T) Y e.homotopyInvHomId
  homotopyInvHomId := by
    rw [← dualMap_comp, ← dualMap_id K Y]
    exact dualHomotopy (T := T) Y e.homotopyHomInvId

private abbrev toInt (T : Type u) [CommRing T] :=
  ModuleCat.restrictScalars.{u,0,u} (Int.castRingHom T)

private def dualForgetIso {T : Type u} [CommRing T] (K : ChainComplex (ModuleCat.{u} T) ℕ) :
    ((toInt T).mapHomologicalComplex (ComplexShape.up ℕ)).obj (dual K) ≅
      K.linearYonedaObj ℤ (ModuleCat.of T T) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (AddEquiv.refl (K.X n ⟶ ModuleCat.of T T)).toIntLinearEquiv.toModuleIso)
    (fun i j _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl)

private theorem adjointOnOne (g : R →+* S) {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (f : M ⟶ (ModuleCat.restrictScalars g).obj N) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv M N).symm f ((1 : S) ⊗ₜ[R,g] x) = f x :=
  congrArg (fun h : M ⟶ (ModuleCat.restrictScalars g).obj N => h x)
    (((ModuleCat.extendRestrictScalarsAdj g).homEquiv M N).apply_symm_apply f)

private def dualCoefficientMap (g : R →+* S) (M : ModuleCat.{u} R) :
    ModuleCat.of R (M ⟶ ModuleCat.of R R) ⟶ (ModuleCat.restrictScalars g).obj
      (ModuleCat.of S ((ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S)) := by
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g
        map_add' := g.map_add
        map_smul' := g.map_mul }
  let adj := ModuleCat.extendRestrictScalarsAdj g
  let N := (ModuleCat.restrictScalars.{u,u,u} g).obj
    (ModuleCat.of S ((ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S))
  refine ModuleCat.ofHom (X := ModuleCat.of R (M ⟶ ModuleCat.of R R)) (Y := N) {
    toFun := fun a => (adj.homEquiv M _).symm (a ≫ γ)
    map_add' := ?_
    map_smul' := ?_ }
  · intro a b
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ((adj.homEquiv M _).symm ((a + b) ≫ γ)) ((1 : S) ⊗ₜ[R,g] x) =
      ((adj.homEquiv M _).symm (a ≫ γ)) ((1 : S) ⊗ₜ[R,g] x) +
        ((adj.homEquiv M _).symm (b ≫ γ)) ((1 : S) ⊗ₜ[R,g] x)
    rw [adjointOnOne g, adjointOnOne g, adjointOnOne g]
    exact g.map_add _ _
  · intro r a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ((adj.homEquiv M _).symm ((r • a) ≫ γ)) ((1 : S) ⊗ₜ[R,g] x) =
      g r * ((adj.homEquiv M _).symm (a ≫ γ)) ((1 : S) ⊗ₜ[R,g] x)
    rw [adjointOnOne g, adjointOnOne g]
    exact g.map_mul _ _

private abbrev dualCoefficientAt (g : R →+* S) (M : ModuleCat.{u} R)
    (a : M ⟶ ModuleCat.of R R) :
    (ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S :=
  dualCoefficientMap g M a

private theorem dualCoefficientMap_apply (g : R →+* S) (M : ModuleCat.{u} R)
    (a : M ⟶ ModuleCat.of R R) (x : M) :
    (dualCoefficientAt g M a) ((1 : S) ⊗ₜ[R,g] x) = g (a x) := by
  exact adjointOnOne g _ x

private def dualCoefficientComplex (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    dual K ⟶ ((ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (dual (extendChain g K)) where
  f n := dualCoefficientMap g (K.X n)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (dualCoefficientAt g (K.X j) (K.d j i ≫ a)) ((1 : S) ⊗ₜ[R,g] x) =
      (dualCoefficientAt g (K.X i) a) ((ModuleCat.extendScalars.{u,u,u} g).map (K.d j i)
        ((1 : S) ⊗ₜ[R,g] x))
    rw [ModuleCat.ExtendScalars.map_tmul]
    exact (dualCoefficientMap_apply g (K.X j) (K.d j i ≫ a) x).trans
      (dualCoefficientMap_apply g (K.X i) a ((K.d j i) x)).symm

private abbrev tensorDualAt (g : R →+* S) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars.{u,u,u} g).obj (ModuleCat.of R (M ⟶ ModuleCat.of R R)) ⟶
      ModuleCat.of S ((ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S) :=
  ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm (dualCoefficientMap g M)

private theorem tensorDualAt_one (g : R →+* S) (M : ModuleCat.{u} R)
    (a : M ⟶ ModuleCat.of R R) :
    tensorDualAt g M ((1 : S) ⊗ₜ[R,g] a) = dualCoefficientAt g M a :=
  adjointOnOne g (dualCoefficientMap g M) a

private def comparisonDualTensorHom (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    ((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (dual K) ⟶ dual (extendChain g K) where
  f n := tensorDualAt g (K.X n)
  comm' i j _ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change _ = _
    simp only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
    change (tensorDualAt g (K.X j) ((1 : S) ⊗ₜ[R,g] (K.d j i ≫ a))) ((1 : S) ⊗ₜ[R,g] x) =
      (tensorDualAt g (K.X i) ((1 : S) ⊗ₜ[R,g] a))
        ((ModuleCat.extendScalars.{u,u,u} g).map (K.d j i) ((1 : S) ⊗ₜ[R,g] x))
    have h₁ := congrArg (fun f : (ModuleCat.extendScalars g).obj (K.X j) ⟶
      ModuleCat.of S S => f ((1 : S) ⊗ₜ[R,g] x))
      (tensorDualAt_one g (K.X j) (K.d j i ≫ a))
    have h₂ := congrArg (fun f : (ModuleCat.extendScalars g).obj (K.X i) ⟶
      ModuleCat.of S S => f ((1 : S) ⊗ₜ[R,g] (K.d j i) x))
      (tensorDualAt_one g (K.X i) a)
    rw [ModuleCat.ExtendScalars.map_tmul]
    exact h₁.trans ((dualCoefficientMap_apply g (K.X j) (K.d j i ≫ a) x).trans
      (h₂.trans (dualCoefficientMap_apply g (K.X i) a ((K.d j i) x))).symm)


private theorem comparisonDualTensorHom_iso (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hf : ∀ n, Module.Free R (K.X n)) (hfin : ∀ n, Module.Finite R (K.X n)) :
    IsIso (comparisonDualTensorHom g K) := by
  suffices ∀ n, IsIso ((comparisonDualTensorHom g K).f n) by
    letI := this
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  letI := g.toAlgebra
  let M := K.X n
  letI : Module.Free R M := hf n
  letI : Module.Finite R M := hfin n
  let e := (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M)
    (N := ModuleCat.of R R)).baseChange R S
  let bc := TensorProduct.isBaseChange R M S
  let E := (e.trans bc.toDualBaseChange).trans
    (ModuleCat.homLinearEquiv (R := S) (S := S)
      (M := (ModuleCat.extendScalars.{u,u,u} g).obj M) (N := ModuleCat.of S S)).symm
  let E' : (((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (dual K)).X n ≅ (dual (extendChain g K)).X n := E.toModuleIso
  have eq : (comparisonDualTensorHom g K).f n = E'.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (tensorDualAt g M ((1 : S) ⊗ₜ[R,g] a)) ((1 : S) ⊗ₜ[R,g] x) =
      (bc.toDualBaseChange ((1 : S) ⊗ₜ[R] a.hom)) ((1 : S) ⊗ₜ[R] x)
    have h := congrArg (fun f : (ModuleCat.extendScalars g).obj M ⟶ ModuleCat.of S S =>
      f ((1 : S) ⊗ₜ[R,g] x)) (tensorDualAt_one g M a)
    have hb := bc.toDualBaseChange_tmul (1 : S) a.hom x
    change (bc.toDualBaseChange ((1 : S) ⊗ₜ[R] a.hom)) ((1 : S) ⊗ₜ[R] x) =
      1 * algebraMap R S (a.hom x) at hb
    rw [one_mul, RingHom.algebraMap_toAlgebra] at hb
    exact h.trans ((dualCoefficientMap_apply g M a x).trans hb.symm)
  rw [eq]
  infer_instance

private theorem dualCoefficient_factor (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    dualCoefficientComplex g K =
      (NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj g).unit
        (ComplexShape.up ℕ)).app (dual K) ≫
      ((ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (comparisonDualTensorHom g K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change dualCoefficientAt g (K.X n) a = tensorDualAt g (K.X n) ((1 : S) ⊗ₜ[R,g] a)
  exact (tensorDualAt_one g (K.X n) a).symm

private def dualForgetRestrictIso (g : R →+* S) (K : ChainComplex (ModuleCat.{u} S) ℕ) :
    ((toInt R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (((ModuleCat.restrictScalars.{u,u,u} g).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (dual K)) ≅ K.linearYonedaObj ℤ (ModuleCat.of S S) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (AddEquiv.refl (K.X n ⟶ ModuleCat.of S S)).toIntLinearEquiv.toModuleIso)
    (fun i j _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl)

private theorem scalarComparison_agrees (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (dualForgetIso K).hom ≫ homBaseChange g K (extendChain g K) (𝟙 _) =
      ((toInt R).mapHomologicalComplex (ComplexShape.up ℕ)).map (dualCoefficientComplex g K) ≫
        (dualForgetRestrictIso g (extendChain g K)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K.X n ⟶ ModuleCat.of R R) at a
  let F := ModuleCat.extendScalars.{u,u,u} g
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g, map_add' := g.map_add, map_smul' := g.map_mul }
  let ε : F.obj (ModuleCat.of R R) ⟶ ModuleCat.of S S :=
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm γ
  change 𝟙 _ ≫ F.map a ≫ ε = dualCoefficientAt g (K.X n) a
  rw [Category.id_comp]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change K.X n at x
  change ε (F.map a ((1 : S) ⊗ₜ[R,g] x)) =
    dualCoefficientAt g (K.X n) a ((1 : S) ⊗ₜ[R,g] x)
  have h := congrArg (fun t => ε t) (ModuleCat.ExtendScalars.map_tmul g a 1 x)
  exact h.trans ((adjointOnOne g γ (a x)).trans (dualCoefficientMap_apply g (K.X n) a x).symm)

private theorem scalarComparison_quasiIso (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hf : ∀ n, Module.Free R (K.X n)) (hfin : ∀ n, Module.Finite R (K.X n))
    (h : QuasiIso ((NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj g).unit (ComplexShape.up ℕ)).app (dual K))) :
    QuasiIso (homBaseChange g K (extendChain g K) (𝟙 _)) := by
  let G := (ModuleCat.restrictScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.up ℕ)
  let t := comparisonDualTensorHom g K
  let η := (NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj g).unit
    (ComplexShape.up ℕ)).app (dual K)
  letI : IsIso t := comparisonDualTensorHom_iso g K hf hfin
  letI : IsIso (G.map t) := Functor.map_isIso G t
  have hGt : QuasiIso (G.map t) := quasiIso_of_isIso _
  have hc : QuasiIso (dualCoefficientComplex g K) := by
    rw [dualCoefficient_factor]
    exact quasiIso_comp η (G.map t) (hφ := h) (hφ' := hGt)
  let H := (toInt R).mapHomologicalComplex (ComplexShape.up ℕ)
  letI : (toInt R).PreservesHomology := inferInstance
  letI : QuasiIso (dualCoefficientComplex g K) := hc
  letI : QuasiIso (H.map (dualCoefficientComplex g K)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  suffices hcomp :
      QuasiIso ((dualForgetIso K).hom ≫ homBaseChange g K (extendChain g K) (𝟙 _)) by
    letI := hcomp
    exact quasiIso_of_comp_left (dualForgetIso K).hom _
  rw [scalarComparison_agrees]
  exact quasiIso_comp (H.map (dualCoefficientComplex g K)) (dualForgetRestrictIso g _).hom

private theorem quotientScalarCompZero (J : Ideal R)
    (P : ProjectiveResolution (ModuleCat.of R (R ⧸ J))) (b : R) (hb : b ∈ J) :
    (b • 𝟙 P.complex) ≫ P.π = 0 := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change P.π.f 0 (b • x) = 0
  rw [map_smul]
  change (Ideal.Quotient.mk J b) * (show R ⧸ J from P.π.f 0 x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_mul]

private theorem extendScalarIdentity (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (b : R) :
    ((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (b • 𝟙 K) = g b • 𝟙 (extendChain g K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  letI := g.toAlgebra
  change ((ModuleCat.extendScalars.{u,u,u} g).map (b • 𝟙 (K.X n)))
    ((1 : S) ⊗ₜ[R,g] x) = g b • ((1 : S) ⊗ₜ[R,g] x)
  rw [ModuleCat.ExtendScalars.map_tmul]
  change ((1 : S) ⊗ₜ[R] (b • x)) = g b • ((1 : S) ⊗ₜ[R] x)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rfl

private theorem dualMap_scalar_id (K : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) :
    dualMap (T := R) (ModuleCat.of R R) (r • 𝟙 K) = r • 𝟙 (dual K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K.X n ⟶ ModuleCat.of R R) at a
  change (dualMap (T := R) (ModuleCat.of R R) (r • 𝟙 K)).f n a = r • a
  rw [dualMap_f_apply, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    Linear.smul_comp, Category.id_comp]

private theorem dualMap_zero (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    dualMap (T := R) (ModuleCat.of R R) (0 : K ⟶ K) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K.X n ⟶ ModuleCat.of R R) at a
  change (dualMap (T := R) (ModuleCat.of R R) (0 : K ⟶ K)).f n a = 0
  rw [dualMap_f_apply, HomologicalComplex.zero_f_apply, zero_comp]
  rfl

private theorem homologyMap_scalar_id (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (r : R) (n : ℕ) :
    HomologicalComplex.homologyMap (r • 𝟙 C) n = r • 𝟙 (C.homology n) := by
  have e : (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) n).map
      (r • 𝟙 C) = r • 𝟙 (C.sc n) := rfl
  change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map
    (r • 𝟙 C)) = _
  rw [e, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

private theorem dualHomologyKilled (g : R →+* S) (I : Ideal R) (k : ℕ)
    (P : ProjectiveResolution (ModuleCat.of R (R ⧸ I ^ k))) (n : ℕ) :
    ((I.map g) ^ k • ⊤ : Submodule S ((dual (extendChain g P.complex)).homology n)) = ⊥ := by
  rw [← Submodule.le_annihilator_iff, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro b hb
  apply Submodule.mem_annihilator.mpr
  intro x _
  let h := ProjectiveResolution.liftHomotopyZero (P := P) (Q := P) (b • 𝟙 P.complex)
    (quotientScalarCompZero (I ^ k) P b hb)
  have hg := (ModuleCat.extendScalars.{u,u,u} g).mapHomotopy h
  change Homotopy (g := ((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex
    (ComplexShape.down ℕ)).map 0) _ at hg
  rw [extendScalarIdentity, Functor.map_zero] at hg
  have hd := dualHomotopy (T := S) (ModuleCat.of S S) hg
  rw [dualMap_scalar_id, dualMap_zero] at hd
  have he := hd.homologyMap_eq n
  rw [homologyMap_scalar_id, HomologicalComplex.homologyMap_zero] at he
  exact congrArg (fun f => f x) he

private theorem finiteDualHomology [IsNoetherianRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfin : ∀ n, Module.Finite R (K.X n)) (n : ℕ) :
    Module.Finite R ((dual K).homology n) := by
  let C := dual K
  letI : Module.Finite R (K.X n) := hfin n
  let hL : IsNoetherian R ((K.X n) →ₗ[R] (ModuleCat.of R R)) :=
    isNoetherian_linearMap R (ModuleCat.of R R) (K.X n)
  letI : Module.Finite R ((K.X n) →ₗ[R] (ModuleCat.of R R)) :=
    ⟨hL.noetherian ⊤⟩
  letI : Module.Finite R (K.X n ⟶ ModuleCat.of R R) :=
    Module.Finite.equiv
      (ModuleCat.homLinearEquiv (R := R) (S := R) (M := K.X n) (N := ModuleCat.of R R)).symm
  let T := C.sc n
  letI : IsNoetherian R T.X₂ := by
    change IsNoetherian R (K.X n ⟶ ModuleCat.of R R)
    exact isNoetherian_of_isNoetherianRing_of_finite R _
  letI : Module.Finite R T.moduleCatLeftHomologyData.H := by
    change Module.Finite R (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles)
    infer_instance
  exact Module.Finite.equiv T.moduleCatHomologyIso.toLinearEquiv.symm

private abbrev scalarComparison (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :=
  homBaseChange g K (extendChain g K) (𝟙 _)

private theorem homBaseChange_factor (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (L : ChainComplex (ModuleCat.{u} S) ℕ)
    (e : L ⟶ extendChain g K) :
    homBaseChange g K L e = scalarComparison g K ≫ dualMap (T := ℤ) (ModuleCat.of S S) e := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  unfold homBaseChange
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.comp_apply]
  rfl

private theorem scalarComparison_natural (g : R →+* S)
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) :
    dualMap (T := ℤ) (ModuleCat.of R R) f ≫ scalarComparison g K =
      scalarComparison g L ≫ dualMap (T := ℤ) (ModuleCat.of S S)
        (((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.down ℕ)).map f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (L.X n ⟶ ModuleCat.of R R) at a
  let F := ModuleCat.extendScalars.{u,u,u} g
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g, map_add' := g.map_add, map_smul' := g.map_mul }
  let ε : F.obj (ModuleCat.of R R) ⟶ ModuleCat.of S S :=
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm γ
  change 𝟙 _ ≫ F.map (f.f n ≫ a) ≫ ε = F.map (f.f n) ≫ (𝟙 _ ≫ F.map a ≫ ε)
  rw [Category.id_comp, Category.id_comp, Functor.map_comp, Category.assoc]

private theorem scalarComparison_of_homotopyEquiv (g : R →+* S)
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (e : HomotopyEquiv K L)
    (h : QuasiIso (scalarComparison g K)) : QuasiIso (scalarComparison g L) := by
  let p := (dualHomotopyEquiv (T := ℤ) (ModuleCat.of R R) e).hom
  let q := (dualHomotopyEquiv (T := ℤ) (ModuleCat.of S S)
    ((ModuleCat.extendScalars.{u,u,u} g).mapHomotopyEquiv e)).hom
  haveI : QuasiIso p := inferInstance
  haveI : QuasiIso q := inferInstance
  haveI : QuasiIso (scalarComparison g K) := h
  have he : p ≫ scalarComparison g K = scalarComparison g L ≫ q :=
    scalarComparison_natural g e.hom
  haveI : QuasiIso (scalarComparison g L ≫ q) := he ▸ (inferInstance : QuasiIso (p ≫ scalarComparison g K))
  exact quasiIso_of_comp_right (scalarComparison g L) q

private theorem completionComparison_of_scalar
    {B A : Type u} [CommRing B] [CommRing A] [IsNoetherianRing B]
    (φ : B →+* A) (I : Ideal B) (k : ℕ)
    (P : ProjectiveResolution (ModuleCat.of B (B ⧸ I ^ k)))
    (h : QuasiIso (scalarComparison (algebraMap A (AdicCompletion (I.map φ) A))
      (extendChain φ P.complex))) :
    QuasiIso (completionComparison φ I k P) := by
  let f := algebraMap B (AdicCompletion I B)
  let g := algebraMap A (AdicCompletion (I.map φ) A)
  let ψ := completedRingMap φ I
  let e : ModuleCat.extendScalars.{u,u,u} f ⋙ ModuleCat.extendScalars.{u,u,u} ψ ≅
      ModuleCat.extendScalars.{u,u,u} φ ⋙ ModuleCat.extendScalars.{u,u,u} g :=
    (ModuleCat.extendScalarsComp f ψ).symm ≪≫
      eqToIso (congrArg (fun m => ModuleCat.extendScalars.{u,u,u} m) (completionSquare φ I)) ≪≫
      ModuleCat.extendScalarsComp φ g
  let α := ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).app P.complex)
  change QuasiIso (homBaseChange g (extendChain φ P.complex)
    (extendChain ψ (completedResolution I k P).complex) α.hom)
  rw [homBaseChange_factor g (extendChain φ P.complex)
    (extendChain ψ (completedResolution I k P).complex) α.hom]
  let D := ModuleCat.of (AdicCompletion (I.map φ) A) (AdicCompletion (I.map φ) A)
  have hα := (dualHomotopyEquiv (T := ℤ) D
    (HomotopyEquiv.ofIso α)).quasiIso_hom
  change QuasiIso (scalarComparison g (extendChain φ P.complex) ≫
    dualMap (T := ℤ) D α.hom)
  exact quasiIso_comp (scalarComparison g (extendChain φ P.complex))
    (dualMap (T := ℤ) D α.hom) (hφ := h) (hφ' := hα)

theorem OMA.solution : type_of% @OMA.S_mo_471585.main := by
  intro B A _ _ _ _ φ I k _
  let M := ModuleCat.of B (B ⧸ I ^ k)
  have hM : Module.Finite B M := by
    change Module.Finite B (B ⧸ I ^ k)
    infer_instance
  let Q := finiteResolution M hM
  let P := ProjectiveResolution.of M
  let K := extendChain φ Q.complex
  let J := I.map φ
  let g := algebraMap A (AdicCompletion J A)
  letI := φ.toAlgebra
  have hf (n : ℕ) : Module.Free A (K.X n) := by
    letI : Module.Free B (Q.complex.X n) := finiteResolution_free M hM n
    change Module.Free A (A ⊗[B] Q.complex.X n)
    infer_instance
  have hfin (n : ℕ) : Module.Finite A (K.X n) := by
    letI : Module.Finite B (Q.complex.X n) := finiteResolution_finite M hM n
    change Module.Finite A (A ⊗[B] Q.complex.X n)
    infer_instance
  have hη := completionComplexUnit J k (dual K) (finiteDualHomology K hfin)
    (dualHomologyKilled φ I k Q)
  have hQ : QuasiIso (scalarComparison g K) := scalarComparison_quasiIso g K hf hfin hη
  let e := (ModuleCat.extendScalars φ).mapHomotopyEquiv (Q.homotopyEquiv P)
  exact completionComparison_of_scalar φ I k P (scalarComparison_of_homotopyEquiv g e hQ)
