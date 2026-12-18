import OMAStatements.S_mo_306063
/- References:
Pierre, Comment on Description of Shapiro lemma by cochain, 2018, https://mathoverflow.net/questions/306063
Amelia Livingston, Shapiro’s lemma for group cohomology, 2025, https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Homological/GroupCohomology/Shapiro.html
Amelia Livingston, The standard and bar resolutions, 2022, https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Homological/Resolution.html
-/

-- Problem: mo-306063 (statement written in this run, statements/mo-306063.lean)
-- Credit: @julianibarz

open CategoryTheory HomologicalComplex

namespace OMA.ShapiroExplicit

universe u v w

variable {R : Type w} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [EnoughProjectives C]

noncomputable abbrev yonedaMap (Y : C) {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    L.linearYonedaObj R Y ⟶ K.linearYonedaObj R Y :=
  (unopFunctor _ _).map ((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex _).map f).op

noncomputable def yonedaHomotopyEquiv (Y : C) {K L : ChainComplex C ℕ}
    (e : HomotopyEquiv K L) :
    HomotopyEquiv (L.linearYonedaObj R Y) (K.linearYonedaObj R Y) := by
  let F := ((linearYoneda R C).obj Y).rightOp
  let T := (F.mapHomologicalComplex (ComplexShape.down ℕ)).op ⋙ unopFunctor (ModuleCat R) _
  have transfer {M N : ChainComplex C ℕ} (f : M ⟶ N) (g : N ⟶ M)
      (h : Homotopy (f ≫ g) (𝟙 M)) :
      Homotopy (T.map g.op ≫ T.map f.op) (𝟙 (T.obj (Opposite.op M))) := by
    have h' := (F.mapHomotopy h).unop
    change Homotopy (T.map (g.op ≫ f.op)) (T.map (𝟙 (Opposite.op M))) at h'
    rw [T.map_comp, T.map_id] at h'
    exact h'
  exact { hom := yonedaMap Y e.hom
          inv := yonedaMap Y e.inv
          homotopyHomInvId := transfer e.inv e.hom e.homotopyInvHomId
          homotopyInvHomId := transfer e.hom e.inv e.homotopyHomInvId }

lemma yoneda_homology_comparison {X : C} (P Q : ProjectiveResolution X) (Y : C)
    (f : P.complex ⟶ Q.complex) (hf : f.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 X) (n : ℕ) :
    homologyMap (yonedaMap (R := R) Y f) n ≫ (P.isoExt n Y).inv = (Q.isoExt n Y).inv := by
  let F := ((linearYoneda R C).obj Y).rightOp
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  let g : K ⟶ L := (F.mapHomologicalComplex _).map f
  let h : L.unop ⟶ K.unop := (unopFunctor _ _).map g.op
  have hd : (Q.isoLeftDerivedObj F n).hom =
      (P.isoLeftDerivedObj F n).hom ≫ homologyMap g n := by
    have hh := P.isoLeftDerivedObj_hom_naturality (𝟙 X) Q f hf F n
    rw [(F.leftDerived n).map_id, Category.id_comp] at hh
    exact hh
  have ho : (L.homologyUnop n).hom ≫ (homologyMap g n).unop =
      homologyMap h n ≫ (K.homologyUnop n).hom := by
    exact congrArg Quiver.Hom.unop (homologyOp_hom_naturality h n)
  change homologyMap h n ≫ (K.homologyUnop n).hom ≫ (P.isoLeftDerivedObj F n).hom.unop =
    (L.homologyUnop n).hom ≫ (Q.isoLeftDerivedObj F n).hom.unop
  have hd' : (Q.isoLeftDerivedObj F n).hom.unop =
      (homologyMap g n).unop ≫ (P.isoLeftDerivedObj F n).hom.unop :=
    congrArg Quiver.Hom.unop hd
  calc
    _ = (homologyMap h n ≫ (K.homologyUnop n).hom) ≫
          (P.isoLeftDerivedObj F n).hom.unop := (Category.assoc _ _ _).symm
    _ = ((L.homologyUnop n).hom ≫ (homologyMap g n).unop) ≫
          (P.isoLeftDerivedObj F n).hom.unop :=
        congrArg (fun z => z ≫ (P.isoLeftDerivedObj F n).hom.unop) ho.symm
    _ = (L.homologyUnop n).hom ≫
          ((homologyMap g n).unop ≫ (P.isoLeftDerivedObj F n).hom.unop) := Category.assoc _ _ _
    _ = _ := congrArg (fun z => (L.homologyUnop n).hom ≫ z) hd'.symm

end OMA.ShapiroExplicit

open CategoryTheory Rep Representation Finsupp TensorProduct
open scoped MonoidalCategory

namespace OMA.ShapiroExplicit

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G)

noncomputable def includeBarTerm (n : ℕ) :
    Rep.free k S (Fin n → S) ⟶ res S.subtype (Rep.free k G (Fin n → G)) :=
  freeLift k S _ fun x => Finsupp.single (S.subtype ∘ x) (MonoidAlgebra.single 1 1)

lemma includeBarTerm_apply (n : ℕ) (x : Fin n → S) (s : S) (r : k) :
    (includeBarTerm (k := k) S n).hom (Finsupp.single x (MonoidAlgebra.single s r)) =
      Finsupp.single (S.subtype ∘ x) (MonoidAlgebra.single s.val r) := by
  simp [includeBarTerm]

noncomputable def includeBar :
    (barResolution k S).complex ⟶
      ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex where
  f n := includeBarTerm (k := k) S n
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    change includeBarTerm (k := k) S (j + 1) ≫ (resFunctor S.subtype).map ((barComplex k G).d (j + 1) j) =
      (barComplex k S).d (j + 1) j ≫ includeBarTerm S j
    rw [barComplex.d_def, barComplex.d_def]
    apply free_ext
    intro x
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    rw [includeBarTerm_apply, Subgroup.coe_one]
    change (barComplex.d k G j).hom _ = _
    rw [barComplex.d_single, barComplex.d_single, map_add, map_sum, includeBarTerm_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [includeBarTerm_apply (k := k)]
    rw [Subgroup.coe_one, Fin.comp_contractNth _ _ (map_mul S.subtype) i x]

noncomputable abbrev restrictedBar : ProjectiveResolution (Rep.trivial k S k) :=
  (resFunctor (k := k) S.subtype).mapProjectiveResolution (barResolution k G)

lemma bar_aug {H : Type} [Group H] (x : Fin 0 → H) :
    ((barResolution k H).π.f 0).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) = (1 : k) := by
  change (((barComplex.isoStandardComplex k H).hom.f 0) ≫
    (standardComplex.εToSingle₀ k H).f 0).hom _ = _
  change (standardComplex.ε k H).hom ((diagonalSuccIsoFree k H 0).inv.hom
    (Finsupp.single x (MonoidAlgebra.single 1 1))) = _
  have step1 : (leftRegularTensorTrivialIsoFree k H (Fin 0 → H)).inv.hom
      (Finsupp.single x (MonoidAlgebra.single 1 (1 : k))) =
        MonoidAlgebra.single 1 1 ⊗ₜ[k] MonoidAlgebra.single x 1 :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x 1 1
  have step2 : (diagonalSuccIsoFree k H 0).inv.hom
      (Finsupp.single x (MonoidAlgebra.single 1 (1 : k))) =
        MonoidAlgebra.single ((Action.diagonalSuccIsoTensorTrivial H 0).inv.hom ((1 : H), x)) 1 := by
    simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    rw [step1]
    simp only [Action.tensorObj_V]
    have h₁ := Representation.linearizeMap_single (k := k)
      (Action.diagonalSuccIsoTensorTrivial H 0).inv ((1 : H), x) ((1 : k) * 1)
    have h₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
      (X := Action.leftRegular H) (Y := Action.trivial H (Fin 0 → H)) (1 : H) x 1 1
    exact ((congrArg (fun z => (Representation.linearizeMap
      (Action.diagonalSuccIsoTensorTrivial H 0).inv) z) h₂).trans h₁).trans (by rw [mul_one])
  rw [step2]
  simp [standardComplex.ε]

lemma includeBar_zero :
    (includeBar (k := k) S).f 0 ≫ (restrictedBar (k := k) S).π.f 0 =
      (barResolution k S).π.f 0 ≫ 𝟙 (Rep.trivial k S k) := by
  refine Eq.trans ?_ (Category.comp_id _).symm
  apply free_ext
  intro x
  change ((barResolution k G).π.f 0).hom ((includeBarTerm (k := k) S 0).hom
    (Finsupp.single x (MonoidAlgebra.single 1 1))) = _
  rw [includeBarTerm_apply, Subgroup.coe_one]
  exact (bar_aug (k := k) (S.subtype ∘ x)).trans (bar_aug (k := k) x).symm

lemma includeBar_π :
    includeBar (k := k) S ≫ (restrictedBar (k := k) S).π = (barResolution k S).π := by
  let f : ProjectiveResolution.Hom (barResolution k S) (restrictedBar (k := k) S)
      (𝟙 (Rep.trivial k S k)) :=
    ⟨includeBar S, includeBar_zero S⟩
  exact f.hom_comp_π.trans (by
    rw [(ChainComplex.single₀ (Rep k S)).map_id, Category.comp_id])

noncomputable def barEquiv :
    HomotopyEquiv (barResolution k S).complex (restrictedBar (k := k) S).complex := by
  let P := barResolution k S
  let Q := restrictedBar (k := k) S
  let f := includeBar (k := k) S
  let g := (ProjectiveResolution.homotopyEquiv Q P).hom
  have hf : f ≫ Q.π = P.π := includeBar_π S
  have hg : g ≫ P.π = Q.π := ProjectiveResolution.homotopyEquiv_hom_π Q P
  have hs : (ChainComplex.single₀ (Rep k S)).map (𝟙 (Rep.trivial k S k)) = 𝟙 _ :=
    (ChainComplex.single₀ (Rep k S)).map_id _
  exact { hom := f, inv := g
          homotopyHomInvId := ProjectiveResolution.liftHomotopy (𝟙 (Rep.trivial k S k)) (f ≫ g) (𝟙 _)
            (by rw [Category.assoc, hg, hf, hs, Category.comp_id])
            (by rw [Category.id_comp, hs, Category.comp_id])
          homotopyInvHomId := ProjectiveResolution.liftHomotopy (𝟙 (Rep.trivial k S k)) (g ≫ f) (𝟙 _)
            (by rw [Category.assoc, hf, hg, hs, Category.comp_id])
            (by rw [Category.id_comp, hs, Category.comp_id]) }

end OMA.ShapiroExplicit

open CategoryTheory Rep Representation groupCohomology OMA.S_mo_306063

namespace OMA.ShapiroExplicit

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep k S)

lemma proj_apply (g : G) (a : A) :
    (projSubgroup S A).hom (IndV.mk S.subtype A.ρ g a) =
      open scoped Classical in
      if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ a else 0 := by
  classical
  by_cases hg : g ∈ S <;> simp [projSubgroup, hg]

open scoped Classical in
lemma indCoind_proj [Finite G] :
    (resFunctor S.subtype).map (indCoindIso A).hom ≫ evalOne S A = projSubgroup S A := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply IndV.hom_ext
  intro g
  ext a
  change ((indCoindIso A).hom.hom.toLinearMap (IndV.mk S.subtype A.ρ g a)).1 1 = _
  rw [indCoindIso_hom_hom_toLinearMap]
  change (A.indToCoind (IndV.mk S.subtype A.ρ g a)).1 1 =
    (projSubgroup S A).hom (IndV.mk S.subtype A.ρ g a)
  rw [proj_apply]
  have hrel : (QuotientGroup.rightRel S) (1 : G) g ↔ g ∈ S := by
    constructor
    · rintro ⟨s, hs⟩
      have he : (s : G) * g = 1 := hs
      have he' : (s : G) = g⁻¹ := by simpa using eq_mul_inv_iff_mul_eq.mpr he
      exact S.inv_mem_iff.mp (he' ▸ s.2)
    · intro hg
      exact ⟨⟨g, hg⟩⁻¹, inv_mul_cancel g⟩
  by_cases hg : g ∈ S
  · simp [Rep.indToCoind, Rep.indToCoindAux, hg, hrel.mpr hg]
    congr 2
  · simp [Rep.indToCoind, Rep.indToCoindAux, hg, mt hrel.mp hg]

end OMA.ShapiroExplicit

open CategoryTheory Rep Representation groupCohomology OMA.S_mo_306063
open HomologicalComplex

namespace OMA.ShapiroExplicit

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S)

noncomputable def coindToRestricted :
    inhomogeneousCochains (coind S.subtype A) ≅
      (restrictedBar (k := k) S).complex.linearYonedaObj k A :=
  inhomogeneousCochainsIso (coind S.subtype A) ≪≫
    (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).symm

lemma coind_factor :
    cochainsMap S.subtype (evalOne S A) =
      (coindToRestricted S A).hom ≫ yonedaMap (R := k) A (includeBar S) ≫
        (inhomogeneousCochainsIso A).inv := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext x
  change (c (S.subtype ∘ x)).1 1 =
    ((freeLift k G (coind S.subtype A) c).hom
      ((includeBarTerm (k := k) S i).hom (Finsupp.single x (MonoidAlgebra.single 1 1)))).1 1
  rw [includeBarTerm_apply, Subgroup.coe_one]
  simp

noncomputable def coindEquiv :
    HomotopyEquiv (inhomogeneousCochains (coind S.subtype A)) (inhomogeneousCochains A) :=
  (HomotopyEquiv.ofIso (coindToRestricted S A)).trans
    ((yonedaHomotopyEquiv (R := k) A (barEquiv (k := k) S)).trans
      (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A).symm))

lemma coindEquiv_hom :
    (coindEquiv S A).hom = cochainsMap S.subtype (evalOne S A) :=
  (coind_factor S A).symm

lemma coind_map_eq (i : ℕ) :
    groupCohomology.map S.subtype (evalOne S A) i = (groupCohomology.coindIso A i).hom := by
  let P := barResolution k S
  let Q := restrictedBar (k := k) S
  have h := yoneda_homology_comparison (R := k) P Q A (includeBar S) (includeBar_zero S) i
  have h' : homologyMap (yonedaMap (R := k) A (includeBar S)) i ≫
      (groupCohomologyIso A i P).inv = (groupCohomologyIso A i Q).inv := by
    change _ ≫ (P.isoExt i A).inv ≫ (groupCohomologyIsoExt A i).inv =
      (Q.isoExt i A).inv ≫ (groupCohomologyIsoExt A i).inv
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ (groupCohomologyIsoExt A i).inv) h)
  let E := inhomogeneousCochainsIso A
  let J := isoOfQuasiIsoAt (HomotopyEquiv.ofIso E).hom i
  let F := homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) i
  have hJ : J = F.mapIso E := Iso.ext rfl
  have hP : (groupCohomologyIso A i P).inv = homologyMap E.inv i := by
    change (P.isoExt i A).inv ≫ (P.isoExt i A).hom ≫ J.inv = _
    exact (Iso.inv_hom_id_assoc _ _).trans (congrArg Iso.inv hJ)
  let c := (coindToRestricted S A).hom
  let b := yonedaMap (R := k) A (includeBar S)
  have hcomp : homologyMap (c ≫ b ≫ E.inv) i =
      homologyMap c i ≫ homologyMap b i ≫ homologyMap E.inv i :=
    (homologyMap_comp c (b ≫ E.inv) i).trans
      (congrArg (fun z => homologyMap c i ≫ z) (homologyMap_comp b E.inv i))
  have hfin : homologyMap b i ≫ homologyMap E.inv i = (groupCohomologyIso A i Q).inv :=
    (congrArg (fun z => homologyMap b i ≫ z) hP.symm).trans h'
  exact (congrArg (fun f => homologyMap f i) (coind_factor S A)).trans
    (hcomp.trans (congrArg (fun z => homologyMap c i ≫ z) hfin))

open scoped Classical in
noncomputable def indToCoindCochainIso [Finite G] :
    inhomogeneousCochains (ind S.subtype A) ≅ inhomogeneousCochains (coind S.subtype A) where
  hom := cochainsMap (MonoidHom.id G) (indCoindIso A).hom
  inv := cochainsMap (MonoidHom.id G) (indCoindIso A).inv
  hom_inv_id := by
    rw [← cochainsMap_id_comp, Iso.hom_inv_id]
    exact cochainsMap_id
  inv_hom_id := by
    rw [← cochainsMap_id_comp, Iso.inv_hom_id]
    exact cochainsMap_id

noncomputable def indEquiv [Finite G] :
    HomotopyEquiv (inhomogeneousCochains (ind S.subtype A)) (inhomogeneousCochains A) :=
  (HomotopyEquiv.ofIso (indToCoindCochainIso S A)).trans (coindEquiv S A)

lemma cochains_precomp {B C : Rep.{0} k G} (t : B ⟶ C) (f : res S.subtype C ⟶ A) :
    cochainsMap (MonoidHom.id G) (A := B) t ≫ cochainsMap S.subtype f =
      cochainsMap S.subtype ((resFunctor S.subtype).map t ≫ f) :=
  (cochainsMap_comp (MonoidHom.id G) S.subtype t f).symm

open scoped Classical in
lemma ind_factor [Finite G] :
    (indToCoindCochainIso S A).hom ≫ cochainsMap S.subtype (evalOne S A) =
      cochainsMap S.subtype (projSubgroup S A) := by
  let t : ind S.subtype A ⟶ coind S.subtype A := (indCoindIso (S := S) A).hom
  exact (cochains_precomp S A t (evalOne S A)).trans
    (congrArg (fun f : res S.subtype (ind S.subtype A) ⟶ A =>
      cochainsMap S.subtype (A := ind S.subtype A) f) (indCoind_proj S A))

lemma indEquiv_hom [Finite G] : (indEquiv S A).hom = cochainsMap S.subtype (projSubgroup S A) := by
  change (indToCoindCochainIso S A).hom ≫ (coindEquiv S A).hom = _
  exact (congrArg (fun f => (indToCoindCochainIso S A).hom ≫ f) (coindEquiv_hom S A)).trans
    (ind_factor S A)

end OMA.ShapiroExplicit

open OMA.ShapiroExplicit in
theorem OMA.solution : type_of% @OMA.S_mo_306063.main := by
  intro k G _ _ S A
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, ⟨⟨coindEquiv S A, coindEquiv_hom S A⟩⟩, ?_, ?_⟩
  · intro i
    exact ⟨coind_map_eq S A i, by rw [coind_map_eq]; infer_instance⟩
  · intro _
    refine ⟨proj_apply S A, fun _ _ _ => rfl, ⟨⟨indEquiv S A, indEquiv_hom S A⟩⟩, ?_⟩
    intro i
    change IsIso (homologyMap (cochainsMap S.subtype (projSubgroup S A)) i)
    rw [← indEquiv_hom]
    infer_instance
