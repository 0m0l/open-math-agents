import OMAStatements.S_mo_211517

open CategoryTheory OMA.S_mo_211517

namespace OMA.P_mo_211517

universe u

section ExtendProperties

variable {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
  (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
  (adj : φ_! ⊣ ModuleCat.restrictScalars.{u} φ)

include φ adj

private lemma extend_map_add
    {X Y : ModuleCat.{u} R} (f g : X ⟶ Y) :
    φ_!.map (f + g) = φ_!.map f + φ_!.map g := by
  apply (adj.homEquiv X (φ_!.obj Y)).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
  have hf := adj.unit.naturality f
  have hg := adj.unit.naturality g
  have hfg := adj.unit.naturality (f + g)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hf hg hfg
  rw [← hf, ← hg, ← hfg, Preadditive.add_comp]

private lemma extend_additive : φ_!.Additive where
  map_add := by intro X Y f g; exact extend_map_add φ φ_! adj f g

private lemma extend_map_zero {X Y : ModuleCat.{u} R} :
    φ_!.map (0 : X ⟶ Y) = 0 := by
  have h := extend_map_add φ φ_! adj (0 : X ⟶ Y) 0
  simpa using h

private noncomputable def extendFinIso (n : ℕ) :
    φ_!.obj (ModuleCat.of R (Fin n → R)) ≅ ModuleCat.of S (Fin n → S) := by
  let F_R : ModuleCat.{u} R := ModuleCat.of R (Fin n → R)
  let F_S : ModuleCat.{u} S := ModuleCat.of S (Fin n → S)
  let RF_S : ModuleCat.{u} R := (ModuleCat.restrictScalars.{u} φ).obj F_S
  let fwdLin : F_R →ₗ[R] RF_S :=
    { toFun := fun v => (fun i => φ (v i) : Fin n → S)
      map_add' := fun v w => by
        change (fun i => φ (v i + w i)) = (fun i => φ (v i) + φ (w i))
        ext i; exact map_add φ (v i) (w i)
      map_smul' := fun r v => by
        change (fun i => φ (r * v i)) = (fun i => φ r * φ (v i))
        ext i; exact map_mul φ r (v i) }
  let fwdR : F_R ⟶ RF_S := ConcreteCategory.ofHom (C := ModuleCat.{u} R) fwdLin
  let fwd : φ_!.obj F_R ⟶ F_S := (adj.homEquiv F_R F_S).symm fwdR
  let u : Fin n → φ_!.obj F_R := fun i => (adj.unit.app F_R).hom (Pi.single i (1 : R))
  let bwdLin : F_S →ₗ[S] φ_!.obj F_R :=
    { toFun := fun w => ∑ i : Fin n, w i • u i
      map_add' := fun w₁ w₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (w₁ i + w₂ i) • u i = w₁ i • u i + w₂ i • u i
        rw [add_smul]
      map_smul' := fun s w => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (s * w i) • u i = s • (w i • u i)
        rw [mul_smul] }
  let bwd : F_S ⟶ φ_!.obj F_R := ConcreteCategory.ofHom (C := ModuleCat.{u} S) bwdLin
  have hfwd_unit : ∀ v : Fin n → R,
      fwd.hom ((adj.unit.app F_R).hom v : φ_!.obj F_R) = fun i => φ (v i) := by
    intro v
    have h0 : adj.homEquiv F_R F_S fwd = fwdR := (adj.homEquiv F_R F_S).apply_symm_apply fwdR
    rw [Adjunction.homEquiv_unit] at h0
    exact congrArg (fun k => k.hom v) h0
  refine
    { hom := fwd
      inv := bwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (adj.homEquiv F_R (φ_!.obj F_R)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hstep :
        bwd.hom (fwd.hom ((adj.unit.app F_R).hom v : φ_!.obj F_R)) =
        ((adj.unit.app F_R).hom v : φ_!.obj F_R) := by
      rw [hfwd_unit v]
      change (∑ i : Fin n, φ (v i) • u i) = ((adj.unit.app F_R).hom v : φ_!.obj F_R)
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
    exact hstep
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change fwd.hom (∑ i : Fin n, w i • u i) = w
    ext j
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin n, (fwd.hom (w i • u i)) j = if i = j then w i else 0 := by
      intro i
      rw [map_smul]
      change w i * (fwd.hom ((adj.unit.app F_R).hom (Pi.single i (1 : R)) : φ_!.obj F_R)) j = _
      rw [hfwd_unit (Pi.single i (1 : R))]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]
      · simp [hij]
    simp_rw [hterm]
    simp

private lemma finitePresentation_extend
    (M : ModuleCat.{u} R) (hM : Module.FinitePresentation R M) :
    Module.FinitePresentation S (φ_!.obj M) := by
  have := hM
  obtain ⟨n, m, f, g, hsurj, hexact⟩ := Module.FinitePresentation.exists_fin' R M
  let F_n : ModuleCat.{u} R := ModuleCat.of R (Fin n → R)
  let F_m : ModuleCat.{u} R := ModuleCat.of R (Fin m → R)
  let fM : F_n ⟶ M := ConcreteCategory.ofHom (C := ModuleCat.{u} R) f
  let gM : F_m ⟶ F_n := ConcreteCategory.ofHom (C := ModuleCat.{u} R) g
  let en := extendFinIso φ φ_! adj n
  let em := extendFinIso φ φ_! adj m
  let fS : (Fin n → S) →ₗ[S] φ_!.obj M := (φ_!.map fM).hom.comp en.inv.hom
  let gS : (Fin m → S) →ₗ[S] (Fin n → S) := en.hom.hom.comp ((φ_!.map gM).hom.comp em.inv.hom)
  have hf_surj : Function.Surjective (φ_!.map fM).hom := by
    rw [← LinearMap.range_eq_top]
    let Q := ModuleCat.of S (φ_!.obj M ⧸ LinearMap.range (φ_!.map fM).hom)
    let q : φ_!.obj M ⟶ Q := ConcreteCategory.ofHom (C := ModuleCat.{u} S) (Submodule.mkQ _)
    have hqf : φ_!.map fM ≫ q = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    have hq_adj : adj.unit.app M ≫ (ModuleCat.restrictScalars.{u} φ).map q = 0 := by
      have h1 : fM ≫ adj.unit.app M ≫ (ModuleCat.restrictScalars.{u} φ).map q = 0 := by
        have h0 := congrArg (adj.homEquiv F_n Q) hqf
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at h0
        have hnat := adj.unit.naturality fM
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc] at h0
        rw [CategoryTheory.Functor.map_zero, Limits.comp_zero] at h0
        exact h0
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact congrArg (fun k => k.hom x) h1
    have hq0 : q = 0 := by
      apply (adj.homEquiv M Q).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero,
        Limits.comp_zero]
      exact hq_adj
    rw [eq_top_iff]
    intro x _
    have hx0 : q.hom x = 0 := congrArg (fun k => k.hom x) hq0
    exact (Submodule.Quotient.mk_eq_zero _).mp hx0
  have hfS_surj : Function.Surjective fS := by
    intro y
    obtain ⟨x, rfl⟩ := hf_surj y
    refine ⟨en.hom.hom x, ?_⟩
    change (φ_!.map fM).hom (en.inv.hom (en.hom.hom x)) = (φ_!.map fM).hom x
    have hinv : en.inv.hom (en.hom.hom x) = x := congrArg (fun k => k.hom x) en.hom_inv_id
    rw [hinv]
  have hker_eq : LinearMap.ker fS = LinearMap.range gS := by
    apply le_antisymm
    · intro v hv
      have hxker : en.inv.hom v ∈ LinearMap.ker (φ_!.map fM).hom := hv
      let K := LinearMap.range (φ_!.map gM).hom
      let Q := ModuleCat.of S (φ_!.obj F_n ⧸ K)
      let q : φ_!.obj F_n ⟶ Q := ConcreteCategory.ofHom (C := ModuleCat.{u} S) K.mkQ
      have hdesc : ∀ x : F_n, f x = 0 →
          ((adj.unit.app F_n ≫ (ModuleCat.restrictScalars.{u} φ).map q).hom x) = 0 := by
        intro x hx
        have hxrange : x ∈ LinearMap.range g := by
          rw [← LinearMap.exact_iff.mp hexact]
          exact hx
        obtain ⟨z, rfl⟩ := hxrange
        have hnat := adj.unit.naturality gM
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
        have hnat' : ((adj.unit.app F_n).hom (gM.hom z) : φ_!.obj F_n) =
            (φ_!.map gM).hom ((adj.unit.app F_m).hom z : φ_!.obj F_m) :=
          congrArg (fun k => k.hom z) hnat
        change q.hom ((adj.unit.app F_n).hom (gM.hom z) : φ_!.obj F_n) = 0
        rw [hnat']
        exact (Submodule.Quotient.mk_eq_zero K).mpr ⟨((adj.unit.app F_m).hom z : φ_!.obj F_m), rfl⟩
      have hfactorR : ∃ hR : M ⟶ (ModuleCat.restrictScalars.{u} φ).obj Q,
          fM ≫ hR = adj.unit.app F_n ≫ (ModuleCat.restrictScalars.{u} φ).map q := by
        let qR : F_n →ₗ[R] (ModuleCat.restrictScalars.{u} φ).obj Q :=
          (adj.unit.app F_n ≫ (ModuleCat.restrictScalars.{u} φ).map q).hom
        have hle : LinearMap.ker f ≤ LinearMap.ker qR := fun x hx => hdesc x hx
        let qQuot : (F_n ⧸ LinearMap.ker f) →ₗ[R] (ModuleCat.restrictScalars.{u} φ).obj Q :=
          Submodule.liftQ (LinearMap.ker f) qR hle
        let eQuot : (F_n ⧸ LinearMap.ker f) ≃ₗ[R] M :=
          LinearMap.quotKerEquivOfSurjective f hsurj
        refine ⟨ConcreteCategory.ofHom (C := ModuleCat.{u} R) (qQuot.comp eQuot.symm.toLinearMap),
          ?_⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have he : eQuot.symm (f x) = Submodule.Quotient.mk x :=
          eQuot.injective (by simp [eQuot])
        change qQuot (eQuot.symm (f x)) = qR x
        rw [he]
        rfl
      obtain ⟨hR, hhR⟩ := hfactorR
      let hS : φ_!.obj M ⟶ Q := (adj.homEquiv M Q).symm hR
      have hfq : φ_!.map fM ≫ hS = q := by
        apply (adj.homEquiv F_n Q).injective
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
          ← Category.assoc]
        have hnat := adj.unit.naturality fM
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
        rw [← hnat, Category.assoc]
        have h1 : adj.unit.app M ≫ (ModuleCat.restrictScalars.{u} φ).map hS = hR := by
          have h0 := (adj.homEquiv M Q).apply_symm_apply hR
          rw [Adjunction.homEquiv_unit] at h0
          exact h0
        rw [h1, hhR]
      have hq0 : q.hom (en.inv.hom v) = 0 := by
        have h2 : hS.hom ((φ_!.map fM).hom (en.inv.hom v)) = q.hom (en.inv.hom v) :=
          congrArg (fun k => k.hom (en.inv.hom v)) hfq
        have h3 : (φ_!.map fM).hom (en.inv.hom v) = 0 := hxker
        rw [h3, map_zero] at h2
        exact h2.symm
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero K).mp hq0
      refine ⟨em.hom.hom w, ?_⟩
      change en.hom.hom ((φ_!.map gM).hom (em.inv.hom (em.hom.hom w))) = v
      have hminv : em.inv.hom (em.hom.hom w) = w := congrArg (fun k => k.hom w) em.hom_inv_id
      rw [hminv, hw]
      exact congrArg (fun k => k.hom v) en.inv_hom_id
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hfg : gM ≫ fM = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact hexact.apply_apply_eq_zero z
      have hfgS : φ_!.map gM ≫ φ_!.map fM = 0 := by
        rw [← φ_!.map_comp, hfg, extend_map_zero φ φ_! adj]
      change (φ_!.map fM).hom (en.inv.hom (en.hom.hom ((φ_!.map gM).hom (em.inv.hom w)))) = 0
      have hinv : en.inv.hom (en.hom.hom ((φ_!.map gM).hom (em.inv.hom w))) =
          (φ_!.map gM).hom (em.inv.hom w) :=
        congrArg (fun k => k.hom ((φ_!.map gM).hom (em.inv.hom w))) en.hom_inv_id
      rw [hinv]
      exact congrArg (fun k => k.hom (em.inv.hom w)) hfgS
  refine Module.finitePresentation_of_free_of_surjective fS hfS_surj ?_
  rw [hker_eq, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map gS

end ExtendProperties

section AdjHelpers

variable {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
  (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
  (adj : φ_! ⊣ ModuleCat.restrictScalars.{u} φ)

private lemma homEquiv_add {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S}
    (u v : φ_!.obj X ⟶ Y) :
    adj.homEquiv X Y (u + v) = adj.homEquiv X Y u + adj.homEquiv X Y v := by
  simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]

private lemma homEquiv_symm_add {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S}
    (u v : X ⟶ (ModuleCat.restrictScalars.{u} φ).obj Y) :
    (adj.homEquiv X Y).symm (u + v) =
      (adj.homEquiv X Y).symm u + (adj.homEquiv X Y).symm v := by
  apply (adj.homEquiv X Y).injective
  rw [homEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma restrictScalars_faithful : (ModuleCat.restrictScalars.{u} φ).Faithful where
  map_injective {X Y} f g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun k => k.hom x) h

private def yonedaFP (N : ModuleCat.{u} S) : (ModFP S)ᵒᵖ ⥤+ AddCommGrpCat.{u} :=
  let F : (ModFP S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
    { obj := fun X => AddCommGrpCat.of (X.unop.obj ⟶ N)
      map := fun {X Y} h =>
        AddCommGrpCat.ofHom
          (AddMonoidHom.mk' (fun u => h.unop.hom ≫ u)
            (fun u₁ u₂ => Preadditive.comp_add _ _ _ _ u₁ u₂))
      map_id := fun X => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro u
        exact Category.id_comp u
      map_comp := fun f g => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro u
        exact (Category.assoc g.unop.hom f.unop.hom u).symm }
  have : F.Additive :=
    { map_add := fun {X Y} f g => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro u
        exact Preadditive.add_comp _ _ _ f.unop.hom g.unop.hom u }
  AdditiveFunctor.of F

private lemma isIso_counit_of_full
    (hFP : ∀ M : ModuleCat.{u} R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M))
    [φ_!.Additive]
    (hFull : (restrictPresheaf φ_! hFP).Full) :
    IsIso adj.counit := by
  have : (ModuleCat.restrictScalars.{u} φ).Faithful := restrictScalars_faithful φ
  have : (ModuleCat.restrictScalars.{u} φ).Full := by
    refine ⟨fun {N₁ N₂} f => ?_⟩
    let αNat : ((restrictPresheaf φ_! hFP).obj (yonedaFP N₁)).obj ⟶
        ((restrictPresheaf φ_! hFP).obj (yonedaFP N₂)).obj :=
      { app := fun M =>
          AddCommGrpCat.ofHom
            (AddMonoidHom.mk'
              (fun u => (adj.homEquiv M.unop.obj N₂).symm (adj.homEquiv M.unop.obj N₁ u ≫ f))
              (fun u₁ u₂ => by
                let v₁ : φ_!.obj M.unop.obj ⟶ N₁ := u₁
                let v₂ : φ_!.obj M.unop.obj ⟶ N₁ := u₂
                change (adj.homEquiv M.unop.obj N₂).symm (adj.homEquiv M.unop.obj N₁ (v₁ + v₂) ≫ f) =
                  (adj.homEquiv M.unop.obj N₂).symm (adj.homEquiv M.unop.obj N₁ v₁ ≫ f) +
                  (adj.homEquiv M.unop.obj N₂).symm (adj.homEquiv M.unop.obj N₁ v₂ ≫ f)
                rw [homEquiv_add, Preadditive.add_comp, homEquiv_symm_add]))
        naturality := fun {M₁ M₂} k => by
          apply AddCommGrpCat.hom_ext
          ext u
          let v : φ_!.obj M₁.unop.obj ⟶ N₁ := u
          change (adj.homEquiv M₂.unop.obj N₂).symm
              (adj.homEquiv M₂.unop.obj N₁ (φ_!.map k.unop.hom ≫ v) ≫ f) =
            φ_!.map k.unop.hom ≫
              (adj.homEquiv M₁.unop.obj N₂).symm (adj.homEquiv M₁.unop.obj N₁ v ≫ f)
          apply (adj.homEquiv M₂.unop.obj N₂).injective
          rw [Equiv.apply_symm_apply, adj.homEquiv_naturality_left,
            adj.homEquiv_naturality_left, Equiv.apply_symm_apply, Category.assoc] }
    let α : (restrictPresheaf φ_! hFP).obj (yonedaFP N₁) ⟶
        (restrictPresheaf φ_! hFP).obj (yonedaFP N₂) := ⟨αNat⟩
    obtain ⟨β, hβ⟩ := hFull.map_surjective α
    let R_obj : ModFP R := ⟨ModuleCat.of R R, inferInstance⟩
    let S_obj : ModFP S := ⟨ModuleCat.of S S, inferInstance⟩
    let fwdLin : R_obj.obj →ₗ[R] (ModuleCat.restrictScalars.{u} φ).obj S_obj.obj :=
      { toFun := fun r => φ r
        map_add' := map_add φ
        map_smul' := fun r₁ r₂ => map_mul φ r₁ r₂ }
    let eHom : φ_!.obj R_obj.obj ⟶ S_obj.obj :=
      (adj.homEquiv R_obj.obj S_obj.obj).symm (ConcreteCategory.ofHom (C := ModuleCat.{u} R) fwdLin)
    let eFP : (extendFP φ_! hFP).obj R_obj ⟶ S_obj := ⟨eHom⟩
    have he_unit : eHom.hom ((adj.unit.app R_obj.obj).hom (1 : R) : φ_!.obj R_obj.obj) = 1 := by
      have h0 := (adj.homEquiv R_obj.obj S_obj.obj).apply_symm_apply
        (ConcreteCategory.ofHom (C := ModuleCat.{u} R) fwdLin)
      rw [Adjunction.homEquiv_unit] at h0
      have h1 := congrArg (fun k => k.hom (1 : R)) h0
      change eHom.hom ((adj.unit.app R_obj.obj).hom (1 : R) : φ_!.obj R_obj.obj) = φ 1 at h1
      rw [map_one φ] at h1; exact h1
    let ev : ∀ (N : ModuleCat.{u} S), N → (S_obj.obj ⟶ N) := fun N x =>
      ConcreteCategory.ofHom (C := ModuleCat.{u} S)
        { toFun := fun s => s • x
          map_add' := fun s₁ s₂ => add_smul s₁ s₂ x
          map_smul' := fun s₁ s₂ => by simp [mul_smul] }
    have hβ_eval : ∀ x : N₁,
        (β.hom.app (Opposite.op S_obj) (ev N₁ x)).hom (1 : S) = f.hom x := by
      intro x
      have hnat := congrArg (fun k => k (ev N₁ x)) (β.hom.naturality eFP.op)
      have hmatch := congrArg (fun k => k.hom.app (Opposite.op R_obj) (eHom ≫ ev N₁ x)) hβ
      have hcomp : eHom ≫ β.hom.app (Opposite.op S_obj) (ev N₁ x) =
          (adj.homEquiv R_obj.obj N₂).symm
            (adj.homEquiv R_obj.obj N₁ (eHom ≫ ev N₁ x) ≫ f) :=
        hnat.symm.trans hmatch
      have hcomp' := congrArg (fun k => (adj.homEquiv R_obj.obj N₂ k).hom (1 : R)) hcomp
      rw [Equiv.apply_symm_apply] at hcomp'
      simp only [Adjunction.homEquiv_unit, ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp'
      change (β.hom.app (Opposite.op S_obj) (ev N₁ x)).hom
          (eHom.hom ((adj.unit.app R_obj.obj).hom (1 : R) : φ_!.obj R_obj.obj)) =
        f.hom ((ev N₁ x).hom
          (eHom.hom ((adj.unit.app R_obj.obj).hom (1 : R) : φ_!.obj R_obj.obj))) at hcomp'
      rw [he_unit] at hcomp'
      simpa [ev] using hcomp'
    have hsmul : ∀ (s : S) (x : N₁), f.hom (s • x) = s • f.hom x := by
      intro s x
      let rmul : S_obj ⟶ S_obj :=
        ⟨ConcreteCategory.ofHom (C := ModuleCat.{u} S)
          { toFun := fun t => t * s
            map_add' := fun t₁ t₂ => add_mul t₁ t₂ s
            map_smul' := fun a t => by
              change (a * t) * s = a * (t * s)
              exact mul_assoc a t s }⟩
      have hrmul : rmul.hom ≫ ev N₁ x = ev N₁ (s • x) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        change (t * s) • x = t • (s • x)
        exact mul_smul t s x
      have hnat := congrArg (fun k => k (ev N₁ x)) (β.hom.naturality rmul.op)
      change β.hom.app (Opposite.op S_obj) (rmul.hom ≫ ev N₁ x) =
        rmul.hom ≫ β.hom.app (Opposite.op S_obj) (ev N₁ x) at hnat
      rw [hrmul] at hnat
      have h1 := congrArg (fun k => k.hom (1 : S)) hnat
      rw [hβ_eval (s • x)] at h1
      change f.hom (s • x) = (β.hom.app (Opposite.op S_obj) (ev N₁ x)).hom (1 * s) at h1
      rw [one_mul] at h1
      conv_rhs at h1 => rw [show s = s • (1 : S) from ((smul_eq_mul s 1).trans (mul_one s)).symm,
        map_smul, hβ_eval x]
      exact h1
    refine ⟨ConcreteCategory.ofHom (C := ModuleCat.{u} S)
      { toFun := f.hom
        map_add' := f.hom.map_add
        map_smul' := fun s x => hsmul s x }, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  exact adj.counit_isIso_of_R_fully_faithful

end AdjHelpers

section DirectedPresentation

structure PresIdx {R : Type u} [Ring R] (M : Type u) [AddCommGroup M] [Module R M] where
  G : Finset M
  K : Finset (M →₀ R)
  hsupp : ∀ r ∈ K, r.support ⊆ G
  hker : ∀ r ∈ K, Finsupp.linearCombination R id r = 0

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

instance : Preorder (PresIdx (R := R) M) where
  le i j := i.G ⊆ j.G ∧ i.K ⊆ j.K
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

instance : Nonempty (PresIdx (R := R) M) :=
  ⟨⟨∅, ∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩⟩

instance : IsDirectedOrder (PresIdx (R := R) M) where
  directed i j := by
    classical
    refine ⟨⟨i.G ∪ j.G, i.K ∪ j.K, ?_, ?_⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
    · intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · exact (i.hsupp r h).trans Finset.subset_union_left
      · exact (j.hsupp r h).trans Finset.subset_union_right
    · intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · exact i.hker r h
      · exact j.hker r h

private noncomputable def relSubmodule (i : PresIdx (R := R) M) : Submodule R (i.G →₀ R) :=
  Submodule.span R (Set.image (Finsupp.subtypeDomain (· ∈ i.G)) (i.K : Set (M →₀ R)))

private noncomputable def presObj (i : PresIdx (R := R) M) : ModFP R :=
  ⟨ModuleCat.of R ((i.G →₀ R) ⧸ relSubmodule i), by
    refine Module.finitePresentation_of_free_of_surjective (relSubmodule i).mkQ
      (Submodule.mkQ_surjective _) ?_
    rw [Submodule.ker_mkQ]
    classical
    refine ⟨i.K.image (Finsupp.subtypeDomain (· ∈ i.G)), ?_⟩
    simp [relSubmodule, Finset.coe_image]⟩

private noncomputable def presMap {i j : PresIdx (R := R) M} (hij : i ≤ j) :
    (presObj i).obj ⟶ (presObj j).obj := by
  let emb : (i.G →₀ R) →ₗ[R] (j.G →₀ R) :=
    Finsupp.lmapDomain R R (fun x : i.G => (⟨x.1, hij.1 x.2⟩ : j.G))
  have hle : relSubmodule i ≤ LinearMap.ker ((relSubmodule j).mkQ.comp emb) := by
    rw [relSubmodule, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have heq : emb (Finsupp.subtypeDomain (· ∈ i.G) r) = Finsupp.subtypeDomain (· ∈ j.G) r := by
      ext ⟨x, hx⟩
      change (Finsupp.mapDomain (fun y : i.G => (⟨y.1, hij.1 y.2⟩ : j.G))
        (Finsupp.subtypeDomain (· ∈ i.G) r)) ⟨x, hx⟩ = r x
      by_cases hxi : x ∈ i.G
      · have hinj : Function.Injective (fun y : i.G => (⟨y.1, hij.1 y.2⟩ : j.G)) :=
          fun a b hab => Subtype.ext (congrArg (Subtype.val : j.G → M) hab)
        exact Finsupp.mapDomain_apply hinj _ ⟨x, hxi⟩
      · have hrx : r x = 0 := by
          by_contra hne
          exact hxi (i.hsupp r hr (Finsupp.mem_support_iff.mpr hne))
        rw [hrx]
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨⟨y, hy⟩, hyx⟩
        have hval : y = x := congrArg (Subtype.val : j.G → M) hyx
        exact hxi (hval ▸ hy)
    rw [heq]
    exact Submodule.subset_span ⟨r, hij.2 hr, rfl⟩
  exact ConcreteCategory.ofHom (C := ModuleCat.{u} R)
    (Submodule.liftQ (relSubmodule i) ((relSubmodule j).mkQ.comp emb) hle)

private lemma presMap_id (i : PresIdx (R := R) M) :
    presMap (le_refl i) = 𝟙 (presObj i).obj := by
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  change Submodule.Quotient.mk (Finsupp.mapDomain id z) = Submodule.Quotient.mk z
  rw [Finsupp.mapDomain_id]

private lemma presMap_comp {i j k : PresIdx (R := R) M} (hij : i ≤ j) (hjk : j ≤ k) :
    presMap hij ≫ presMap hjk = presMap (hij.trans hjk) := by
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  change Submodule.Quotient.mk
      (Finsupp.mapDomain (fun x : j.G => (⟨x.1, hjk.1 x.2⟩ : k.G))
        (Finsupp.mapDomain (fun x : i.G => (⟨x.1, hij.1 x.2⟩ : j.G)) z)) =
    Submodule.Quotient.mk
      (Finsupp.mapDomain (fun x : i.G => (⟨x.1, (hij.1.trans hjk.1) x.2⟩ : k.G)) z)
  rw [← Finsupp.mapDomain_comp]
  rfl

private noncomputable def presEval (i : PresIdx (R := R) M) : (presObj i).obj ⟶ ModuleCat.of R M := by
  have hle : relSubmodule i ≤ LinearMap.ker (Finsupp.linearCombination R (fun g : i.G => (g : M))) := by
    rw [relSubmodule, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hmap : Finsupp.mapDomain (fun g : i.G => (g : M)) (Finsupp.subtypeDomain (· ∈ i.G) r) = r := by
      ext x
      by_cases hx : x ∈ i.G
      · exact Finsupp.mapDomain_apply Subtype.val_injective _ ⟨x, hx⟩
      · rw [Finsupp.mapDomain_of_notMem_range]
        · symm
          by_contra hne
          exact hx (i.hsupp r hr (Finsupp.mem_support_iff.mpr hne))
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact hx hy
    have hlc : Finsupp.linearCombination R id
        (Finsupp.mapDomain (fun g : i.G => (g : M)) (Finsupp.subtypeDomain (· ∈ i.G) r)) =
        Finsupp.linearCombination R (fun g : i.G => (g : M)) (Finsupp.subtypeDomain (· ∈ i.G) r) :=
      Finsupp.linearCombination_mapDomain _ _ _
    rw [hmap] at hlc
    exact hlc.symm.trans (i.hker r hr)
  exact ConcreteCategory.ofHom (C := ModuleCat.{u} R)
    (Submodule.liftQ (relSubmodule i) (Finsupp.linearCombination R (fun g : i.G => (g : M))) hle)

private lemma presMap_eval {i j : PresIdx (R := R) M} (hij : i ≤ j) :
    presMap hij ≫ presEval j = presEval i := by
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  change Finsupp.linearCombination R (fun g : j.G => (g : M))
      (Finsupp.mapDomain (fun g : i.G => (⟨g.1, hij.1 g.2⟩ : j.G)) z) =
    Finsupp.linearCombination R (fun g : i.G => (g : M)) z
  rw [Finsupp.linearCombination_mapDomain]
  rfl

private lemma presEval_exact {i : PresIdx (R := R) M} {y : (presObj i).obj}
    (hy : (presEval i).hom y = 0) :
    ∃ (j : PresIdx (R := R) M) (hij : i ≤ j), (presMap hij).hom y = 0 := by
  classical
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let r : M →₀ R := Finsupp.mapDomain (fun g : i.G => (g : M)) z
  have hr_supp : r.support ⊆ i.G := by
    intro x hx
    have hx' := Finsupp.mapDomain_support hx
    rcases Finset.mem_image.mp hx' with ⟨⟨g, hg⟩, _, rfl⟩
    exact hg
  have hr_ker : Finsupp.linearCombination R id r = 0 := by
    rw [Finsupp.linearCombination_mapDomain]
    exact hy
  let j : PresIdx (R := R) M :=
    ⟨i.G, insert r i.K,
      fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hr_supp
        · exact i.hsupp s hs',
      fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hr_ker
        · exact i.hker s hs'⟩
  have hij : i ≤ j := ⟨Finset.Subset.rfl, Finset.subset_insert r i.K⟩
  refine ⟨j, hij, ?_⟩
  change Submodule.Quotient.mk (Finsupp.mapDomain id z) = (0 : (i.G →₀ R) ⧸ relSubmodule j)
  rw [Finsupp.mapDomain_id]
  refine (Submodule.Quotient.mk_eq_zero (relSubmodule j)).mpr ?_
  have hz : z = Finsupp.subtypeDomain (· ∈ i.G) r := by
    ext g
    symm
    exact Finsupp.mapDomain_apply Subtype.val_injective z g
  rw [hz]
  exact Submodule.subset_span ⟨r, Finset.mem_insert_self r i.K, rfl⟩

private def singletonIdx (x : M) : PresIdx (R := R) M :=
  ⟨{x}, ∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

private noncomputable def singletonElem (x : M) : (presObj (R := R) (singletonIdx x)).obj :=
  Submodule.Quotient.mk (Finsupp.single ⟨x, Finset.mem_singleton_self x⟩ 1)

private lemma presEval_singleton (x : M) :
    (presEval (R := R) (singletonIdx x)).hom (singletonElem x) = x := by
  change Finsupp.linearCombination R (fun g : (singletonIdx x).G => (g : M))
    (Finsupp.single ⟨x, Finset.mem_singleton_self x⟩ 1) = x
  simp

private lemma exists_factor_R (A : ModFP R) (g : A.obj ⟶ ModuleCat.of R M) :
    ∃ (i : PresIdx (R := R) M) (h : A.obj ⟶ (presObj i).obj), h ≫ presEval i = g := by
  classical
  have := A.property
  obtain ⟨n, m, fA, gA, hsurj, hexact⟩ := Module.FinitePresentation.exists_fin' R A.obj
  let G : Finset M := Finset.univ.image (fun a : Fin n => g.hom (fA (Pi.single a 1)))
  let lift0 : (Fin n → R) →ₗ[R] (G →₀ R) :=
    { toFun := fun v => ∑ a : Fin n,
        v a • Finsupp.single ⟨g.hom (fA (Pi.single a 1)),
          Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩ 1
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (v a + w a) • _ = _
        rw [add_smul]
      map_smul' := fun r v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (r * v a) • _ = _
        rw [mul_smul] }
  have hlc : ∀ v : Fin n → R,
      Finsupp.linearCombination R (fun x : G => (x : M)) (lift0 v) = g.hom (fA v) := by
    intro v
    have hv : v = ∑ a : Fin n, v a • Pi.single a (1 : R) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [lift0, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finsupp.linearCombination_single, one_smul]
  let rel : Fin m → (M →₀ R) := fun b =>
    Finsupp.mapDomain (fun x : G => (x : M)) (lift0 (gA (Pi.single b 1)))
  let K : Finset (M →₀ R) := Finset.univ.image rel
  let i : PresIdx (R := R) M :=
    ⟨G, K,
      fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨b, _, rfl⟩
        intro x hx
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hx) with ⟨⟨y, hy⟩, _, rfl⟩
        exact hy,
      fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨b, _, rfl⟩
        rw [Finsupp.linearCombination_mapDomain]
        change Finsupp.linearCombination R (fun x : G => (x : M)) (lift0 (gA (Pi.single b 1))) = 0
        rw [hlc, hexact.apply_apply_eq_zero, map_zero]⟩
  have hle : LinearMap.ker fA ≤ LinearMap.ker ((relSubmodule i).mkQ.comp lift0) := by
    intro v hv
    have hv' : v ∈ LinearMap.range gA := by
      rw [← LinearMap.exact_iff.mp hexact]
      exact hv
    obtain ⟨w, rfl⟩ := hv'
    have hw : w = ∑ b : Fin m, w b • Pi.single b (1 : R) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hw, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsub : lift0 (gA (Pi.single b 1)) = Finsupp.subtypeDomain (· ∈ G) (rel b) := by
      ext x
      symm
      exact Finsupp.mapDomain_apply Subtype.val_injective _ x
    rw [hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨rel b, Finset.mem_image_of_mem rel (Finset.mem_univ b), rfl⟩)
  let eQuot := LinearMap.quotKerEquivOfSurjective fA hsurj
  let hLin : A.obj →ₗ[R] (presObj i).obj :=
    (Submodule.liftQ (LinearMap.ker fA) ((relSubmodule i).mkQ.comp lift0) hle).comp
      eQuot.symm.toLinearMap
  refine ⟨i, ConcreteCategory.ofHom (C := ModuleCat.{u} R) hLin, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨v, rfl⟩ := hsurj a
  have he : eQuot.symm (fA v) = Submodule.Quotient.mk v := eQuot.injective (by simp [eQuot])
  change (presEval i).hom (hLin (fA v)) = g.hom (fA v)
  change (presEval i).hom ((Submodule.liftQ _ _ hle) (eQuot.symm (fA v))) = g.hom (fA v)
  rw [he, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
  exact hlc v

private lemma exists_factor_R_cat (M : ModuleCat.{u} R) (A : ModFP R) (g : A.obj ⟶ M) :
    ∃ (i : PresIdx (R := R) M) (h : A.obj ⟶ (presObj i).obj), h ≫ presEval i = g :=
  exists_factor_R (R := R) (M := M) A g

end DirectedPresentation

section FullFaithfulPresheaf

variable {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
  (φ_! : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
  (adj : φ_! ⊣ ModuleCat.restrictScalars.{u} φ)

private noncomputable def extEval (N : ModuleCat.{u} S)
    (i : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N)) :
    φ_!.obj (presObj i).obj ⟶ N :=
  (adj.homEquiv (presObj i).obj N).symm (presEval i)

private lemma extMap_eval (N : ModuleCat.{u} S)
    {i j : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N)} (hij : i ≤ j) :
    φ_!.map (presMap hij) ≫ extEval φ φ_! adj N j = extEval φ φ_! adj N i := by
  apply (adj.homEquiv (presObj i).obj N).injective
  rw [adj.homEquiv_naturality_left, extEval, extEval, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, presMap_eval]

private lemma extEval_surj_and_exact [IsIso adj.counit] (N : ModuleCat.{u} S) :
    (∀ x : N, ∃ i y, (extEval φ φ_! adj N i).hom y = x) ∧
    (∀ (i : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N))
      (y : φ_!.obj (presObj i).obj),
      (extEval φ φ_! adj N i).hom y = 0 →
      ∃ (j : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N)) (hij : i ≤ j),
        (φ_!.map (presMap hij)).hom y = 0) := by
  classical
  let N_R := (ModuleCat.restrictScalars.{u} φ).obj N
  let I := PresIdx (R := R) N_R
  let G : I → Type u := fun i => φ_!.obj (presObj i).obj
  let f : ∀ i j, i ≤ j → G i →ₗ[S] G j := fun _ _ hij => (φ_!.map (presMap hij)).hom
  have : DirectedSystem G (fun i j h => f i j h) :=
    { map_self := fun i x => by
        change (φ_!.map (presMap (le_refl i))).hom x = x
        rw [presMap_id, CategoryTheory.Functor.map_id]
        rfl
      map_map := fun i j k hij hjk x => by
        change (φ_!.map (presMap hjk)).hom ((φ_!.map (presMap hij)).hom x) =
          (φ_!.map (presMap (hij.trans hjk))).hom x
        rw [← presMap_comp hij hjk, CategoryTheory.Functor.map_comp]
        rfl }
  let D := Module.DirectLimit G f
  let toN : D →ₗ[S] N :=
    Module.DirectLimit.lift S I G f (fun i => (extEval φ φ_! adj N i).hom)
      (fun i j hij x => congrArg (fun k => k.hom x) (extMap_eval φ φ_! adj N hij))
  let toD_raw : N_R → D := fun x =>
    Module.DirectLimit.of S I G f (singletonIdx x)
      ((adj.unit.app (presObj (singletonIdx x)).obj).hom (singletonElem x) : G (singletonIdx x))
  have hraw : ∀ (i : I) (y : (presObj i).obj),
      toD_raw ((presEval i).hom y) =
        Module.DirectLimit.of S I G f i ((adj.unit.app (presObj i).obj).hom y : G i) := by
    intro i y
    set x := (presEval i).hom y
    obtain ⟨j, hij, hsj⟩ := exists_ge_ge i (singletonIdx x)
    have hdiff : (presEval j).hom
        ((presMap hij).hom y - (presMap hsj).hom (singletonElem x)) = 0 := by
      rw [map_sub]
      have h1 : (presEval j).hom ((presMap hij).hom y) = x :=
        congrArg (fun k => k.hom y) (presMap_eval hij)
      have h2 : (presEval j).hom ((presMap hsj).hom (singletonElem x)) = x :=
        (congrArg (fun k => k.hom (singletonElem x)) (presMap_eval hsj)).trans (presEval_singleton x)
      rw [h1, h2, sub_self]
    obtain ⟨k, hjk, hk0⟩ := presEval_exact hdiff
    have heq : (presMap (hij.trans hjk)).hom y = (presMap (hsj.trans hjk)).hom (singletonElem x) := by
      rw [map_sub, sub_eq_zero] at hk0
      rw [← presMap_comp hij hjk, ← presMap_comp hsj hjk]; exact hk0
    have hunit : ∀ (i₀ : I) (hi₀ : i₀ ≤ k) (z : (presObj i₀).obj),
        f i₀ k hi₀ ((adj.unit.app (presObj i₀).obj).hom z : G i₀) =
          ((adj.unit.app (presObj k).obj).hom ((presMap hi₀).hom z) : G k) := by
      intro i₀ hi₀ z
      have hnat := adj.unit.naturality (presMap hi₀)
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      exact (congrArg (fun m => m.hom z) hnat).symm
    calc toD_raw x
        = Module.DirectLimit.of S I G f k
            (f (singletonIdx x) k (hsj.trans hjk)
              ((adj.unit.app (presObj (singletonIdx x)).obj).hom (singletonElem x))) :=
          (Module.DirectLimit.of_f (R := S) (ι := I) (G := G) (f := f)).symm
      _ = Module.DirectLimit.of S I G f k
            ((adj.unit.app (presObj k).obj).hom ((presMap (hsj.trans hjk)).hom (singletonElem x))) := by
          rw [hunit]
      _ = Module.DirectLimit.of S I G f k
            ((adj.unit.app (presObj k).obj).hom ((presMap (hij.trans hjk)).hom y)) := by
          rw [heq]
      _ = Module.DirectLimit.of S I G f k
            (f i k (hij.trans hjk) ((adj.unit.app (presObj i).obj).hom y)) := by
          rw [← hunit]
      _ = Module.DirectLimit.of S I G f i ((adj.unit.app (presObj i).obj).hom y) :=
          Module.DirectLimit.of_f (R := S) (ι := I) (G := G) (f := f)
  let fromN_R : N_R ⟶ (ModuleCat.restrictScalars.{u} φ).obj (ModuleCat.of S D) :=
    ConcreteCategory.ofHom (C := ModuleCat.{u} R)
      { toFun := toD_raw
        map_add' := fun x₁ x₂ => by
          obtain ⟨j, h₁, h₂⟩ := exists_ge_ge (singletonIdx (R := R) x₁) (singletonIdx (R := R) x₂)
          let y₁ := (presMap h₁).hom (singletonElem x₁)
          let y₂ := (presMap h₂).hom (singletonElem x₂)
          have hx₁ : (presEval j).hom y₁ = x₁ :=
            (congrArg (fun k => k.hom (singletonElem x₁)) (presMap_eval h₁)).trans
              (presEval_singleton x₁)
          have hx₂ : (presEval j).hom y₂ = x₂ :=
            (congrArg (fun k => k.hom (singletonElem x₂)) (presMap_eval h₂)).trans
              (presEval_singleton x₂)
          have hx12 : (presEval j).hom (y₁ + y₂) = x₁ + x₂ := by rw [map_add, hx₁, hx₂]
          rw [← hx12, ← hx₁, ← hx₂, hraw j (y₁ + y₂), hraw j y₁, hraw j y₂, map_add]
          exact map_add (Module.DirectLimit.of S I G f j) _ _
        map_smul' := fun r x => by
          let i := singletonIdx (R := R) x
          let y := singletonElem (R := R) x
          have hx : (presEval i).hom y = x := presEval_singleton x
          have hrx : (presEval i).hom (r • y) = r • x := by rw [map_smul, hx]
          rw [RingHom.id_apply]
          conv_lhs => rw [← hrx]
          conv_rhs => rw [← hx]
          rw [hraw i (r • y), hraw i y]
          let uy : G i := (adj.unit.app (presObj i).obj).hom y
          have hsm : ((adj.unit.app (presObj i).obj).hom (r • y) : G i) = φ r • uy :=
            (adj.unit.app (presObj i).obj).hom.map_smul r y
          change Module.DirectLimit.of S I G f i ((adj.unit.app (presObj i).obj).hom (r • y) : G i) =
            φ r • Module.DirectLimit.of S I G f i uy
          rw [hsm, map_smul] }
  let ff := adj.fullyFaithfulROfIsIsoCounit
  let fromN : N ⟶ ModuleCat.of S D := ff.preimage fromN_R
  have hfromN_apply : ∀ x : N, fromN.hom x = toD_raw x := fun x =>
    congrArg (fun k => k.hom x) (ff.map_preimage fromN_R)
  have hto_from : ∀ x : N, toN (fromN.hom x) = x := by
    intro x
    rw [hfromN_apply]
    let xR : N_R := x
    have h1 : toN (toD_raw xR) =
        (extEval φ φ_! adj N (singletonIdx (R := R) xR)).hom
          ((adj.unit.app (presObj (singletonIdx (R := R) xR)).obj).hom (singletonElem (R := R) xR)) :=
      Module.DirectLimit.lift_of (R := S) (ι := I) (G := G) (f := f) _ _ _
    rw [show toN (toD_raw x) = toN (toD_raw xR) from rfl, h1]
    have h0 := (adj.homEquiv (presObj (singletonIdx (R := R) xR)).obj N).apply_symm_apply
      (presEval (singletonIdx (R := R) xR))
    rw [Adjunction.homEquiv_unit] at h0
    exact (congrArg (fun k => k.hom (singletonElem (R := R) xR)) h0).trans (presEval_singleton xR)
  have hfrom_to : ∀ d : D, fromN.hom (toN d) = d := by
    intro d
    induction d using Module.DirectLimit.induction_on with
    | ih i y =>
      rw [Module.DirectLimit.lift_of]
      have hcomp : extEval φ φ_! adj N i ≫ fromN =
          ConcreteCategory.ofHom (C := ModuleCat.{u} S) (Module.DirectLimit.of S I G f i) := by
        apply (adj.homEquiv (presObj i).obj (ModuleCat.of S D)).injective
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
          ← Category.assoc]
        have h0 := (adj.homEquiv (presObj i).obj N).apply_symm_apply (presEval i)
        rw [Adjunction.homEquiv_unit] at h0
        dsimp only [extEval]
        rw [h0, ff.map_preimage]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact hraw i z
      exact congrArg (fun k => k.hom y) hcomp
  refine ⟨fun x => ?_, fun i y hy => ?_⟩
  · obtain ⟨i, y, hy⟩ := Module.DirectLimit.exists_of (fromN.hom x)
    refine ⟨i, y, ?_⟩
    have := hto_from x
    rw [← hy, Module.DirectLimit.lift_of] at this
    exact this
  · have hd0 : Module.DirectLimit.of S I G f i y = 0 := by
      rw [← hfrom_to (Module.DirectLimit.of S I G f i y), Module.DirectLimit.lift_of, hy, map_zero]
    exact Module.DirectLimit.of.zero_exact hd0

private lemma exists_section_ext [IsIso adj.counit]
    (hFP : ∀ M : ModuleCat.{u} R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M))
    (N : ModFP S) :
    ∃ (i : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N.obj))
      (s : N ⟶ (extendFP φ_! hFP).obj (presObj i)),
      s.hom ≫ extEval φ φ_! adj N.obj i = 𝟙 N.obj := by
  classical
  have := N.property
  obtain ⟨n, m, fN, gN, hsurj, hexact⟩ := Module.FinitePresentation.exists_fin' S N.obj
  obtain ⟨hsurjE, hexactE⟩ := extEval_surj_and_exact φ φ_! adj N.obj
  let I := PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N.obj)
  choose idx elem helem using fun a : Fin n => hsurjE (fN (Pi.single a 1))
  obtain ⟨i₀, hi₀⟩ := Finset.exists_le (Finset.univ.image idx)
  have hle0 : ∀ a : Fin n, idx a ≤ i₀ := fun a =>
    hi₀ (idx a) (Finset.mem_image_of_mem idx (Finset.mem_univ a))
  let lift0 : (Fin n → S) →ₗ[S] φ_!.obj (presObj i₀).obj :=
    { toFun := fun v => ∑ a : Fin n, v a • (φ_!.map (presMap (hle0 a))).hom (elem a)
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (v a + w a) • _ = _
        rw [add_smul]
      map_smul' := fun r v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (r * v a) • _ = _
        rw [mul_smul] }
  have hlift0 : ∀ v : Fin n → S, (extEval φ φ_! adj N.obj i₀).hom (lift0 v) = fN v := by
    intro v
    have hv : v = ∑ a : Fin n, v a • Pi.single a (1 : S) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [lift0, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact (congrArg (fun k => k.hom (elem a)) (extMap_eval φ φ_! adj N.obj (hle0 a))).trans (helem a)
  have hrel0 : ∀ b : Fin m, ∃ j : I, ∃ hij : i₀ ≤ j,
      (φ_!.map (presMap hij)).hom (lift0 (gN (Pi.single b 1))) = 0 := by
    intro b
    apply hexactE i₀
    rw [hlift0, hexact.apply_apply_eq_zero]
  choose idx1 hle1 hkill1 using hrel0
  obtain ⟨i₁, hi₁⟩ := Finset.exists_le (insert i₀ (Finset.univ.image idx1))
  have h01 : i₀ ≤ i₁ := hi₁ i₀ (Finset.mem_insert_self i₀ _)
  let lift1 : (Fin n → S) →ₗ[S] φ_!.obj (presObj i₁).obj :=
    (φ_!.map (presMap h01)).hom.comp lift0
  have hker : LinearMap.ker fN ≤ LinearMap.ker lift1 := by
    intro v hv
    have hv' : v ∈ LinearMap.range gN := by
      rw [← LinearMap.exact_iff.mp hexact]
      exact hv
    obtain ⟨w, rfl⟩ := hv'
    have hw : w = ∑ b : Fin m, w b • Pi.single b (1 : S) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.mem_ker, hw, map_sum, map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, map_smul]
    have hb1 : idx1 b ≤ i₁ :=
      hi₁ (idx1 b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx1 (Finset.mem_univ b)))
    have h0b : (φ_!.map (presMap h01)).hom (lift0 (gN (Pi.single b 1))) = 0 := by
      have hfac : presMap h01 = presMap (hle1 b) ≫ presMap hb1 := (presMap_comp (hle1 b) hb1).symm
      rw [hfac, CategoryTheory.Functor.map_comp]
      change (φ_!.map (presMap hb1)).hom ((φ_!.map (presMap (hle1 b))).hom _) = 0
      rw [hkill1 b, map_zero]
    change w b • (φ_!.map (presMap h01)).hom (lift0 (gN (Pi.single b 1))) = 0
    rw [h0b, smul_zero]
  let eQuot := LinearMap.quotKerEquivOfSurjective fN hsurj
  let sLin : N.obj →ₗ[S] φ_!.obj (presObj i₁).obj :=
    (Submodule.liftQ (LinearMap.ker fN) lift1 hker).comp eQuot.symm.toLinearMap
  refine ⟨i₁, ⟨ConcreteCategory.ofHom (C := ModuleCat.{u} S) sLin⟩, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := hsurj x
  have he : eQuot.symm (fN v) = Submodule.Quotient.mk v := eQuot.injective (by simp [eQuot])
  change (extEval φ φ_! adj N.obj i₁).hom (sLin (fN v)) = fN v
  simp only [sLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, Submodule.liftQ_apply,
    lift1]
  exact (congrArg (fun k => k.hom (lift0 v)) (extMap_eval φ φ_! adj N.obj h01)).trans (hlift0 v)

private lemma exists_equalize_ext [IsIso adj.counit] (N : ModuleCat.{u} S) (A : ModFP S)
    {i : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N)}
    (g₁ g₂ : A.obj ⟶ φ_!.obj (presObj i).obj)
    (hg : g₁ ≫ extEval φ φ_! adj N i = g₂ ≫ extEval φ φ_! adj N i) :
    ∃ (j : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N)) (hij : i ≤ j),
      g₁ ≫ φ_!.map (presMap hij) = g₂ ≫ φ_!.map (presMap hij) := by
  classical
  have := A.property
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := S) (M := A.obj))
  obtain ⟨_, hexactE⟩ := extEval_surj_and_exact φ φ_! adj N
  have hkill : ∀ a : s, ∃ (j : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N))
      (hij : i ≤ j), (φ_!.map (presMap hij)).hom (g₁.hom a.1 - g₂.hom a.1) = 0 := by
    intro a
    apply hexactE i
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun k => k.hom a.1) hg
  choose idx hle h0 using hkill
  obtain ⟨j, hj⟩ := Finset.exists_le (insert i (Finset.univ.image idx))
  have hij : i ≤ j := hj i (Finset.mem_insert_self i _)
  refine ⟨j, hij, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span S (s : Set A.obj) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro a ha
    have ha' : idx ⟨a, ha⟩ ≤ j :=
      hj (idx ⟨a, ha⟩) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ _)))
    have hfac : presMap hij = presMap (hle ⟨a, ha⟩) ≫ presMap ha' :=
      (presMap_comp (hle ⟨a, ha⟩) ha').symm
    change (φ_!.map (presMap hij)).hom (g₁.hom a) = (φ_!.map (presMap hij)).hom (g₂.hom a)
    rw [← sub_eq_zero, ← map_sub, hfac, CategoryTheory.Functor.map_comp]
    change (φ_!.map (presMap ha')).hom ((φ_!.map (presMap (hle ⟨a, ha⟩))).hom _) = 0
    rw [h0 ⟨a, ha⟩, map_zero]
  · simp
  · intro u v _ _ hu hv
    change (φ_!.map (presMap hij)).hom (g₁.hom (u + v)) = (φ_!.map (presMap hij)).hom (g₂.hom (u + v))
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hu hv
  · intro c u _ hu
    change (φ_!.map (presMap hij)).hom (g₁.hom (c • u)) = (φ_!.map (presMap hij)).hom (g₂.hom (c • u))
    rw [map_smul, map_smul, map_smul, map_smul]
    exact congrArg (c • ·) hu

private lemma full_and_faithful_of_isIso_counit [IsIso adj.counit]
    (hFP : ∀ M : ModuleCat.{u} R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M))
    [φ_!.Additive] :
    (restrictPresheaf φ_! hFP).Full ∧ (restrictPresheaf φ_! hFP).Faithful := by
  let Φ := extendFP φ_! hFP
  let RΦ := restrictPresheaf φ_! hFP
  have hFaith : RΦ.Faithful := by
    refine ⟨fun {F G} β₁ β₂ hβ => ?_⟩
    apply InducedCategory.hom_ext
    ext N
    obtain ⟨i₀, s, hs⟩ := exists_section_ext φ φ_! adj hFP N.unop
    let p₀ : Φ.obj (presObj i₀) ⟶ N.unop := ⟨extEval φ φ_! adj N.unop.obj i₀⟩
    have hsp : s ≫ p₀ = 𝟙 N.unop := InducedCategory.hom_ext hs
    have hnat₁ := β₁.hom.naturality p₀.op
    have hnat₂ := β₂.hom.naturality p₀.op
    have hmid : β₁.hom.app (Opposite.op (Φ.obj (presObj i₀))) =
        β₂.hom.app (Opposite.op (Φ.obj (presObj i₀))) :=
      congrArg (fun k => k.hom.app (Opposite.op (presObj i₀))) hβ
    have h1 : β₁.hom.app N = F.obj.map p₀.op ≫ β₁.hom.app (Opposite.op (Φ.obj (presObj i₀))) ≫
        G.obj.map s.op := by
      rw [← Category.assoc, hnat₁, Category.assoc, ← G.obj.map_comp, ← op_comp, hsp, op_id,
        G.obj.map_id, Category.comp_id]
    have h2 : β₂.hom.app N = F.obj.map p₀.op ≫ β₂.hom.app (Opposite.op (Φ.obj (presObj i₀))) ≫
        G.obj.map s.op := by
      rw [← Category.assoc, hnat₂, Category.assoc, ← G.obj.map_comp, ← op_comp, hsp, op_id,
        G.obj.map_id, Category.comp_id]
    rw [h1, h2, hmid]
  have hFull : RΦ.Full := by
    refine ⟨fun {F G} α => ?_⟩
    choose idxS secS hsecS using fun N : ModFP S => exists_section_ext φ φ_! adj hFP N
    let pMap : ∀ (N : ModFP S) (i : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N.obj)),
        Φ.obj (presObj i) ⟶ N := fun N i => ⟨extEval φ φ_! adj N.obj i⟩
    let αApp : ∀ M : ModFP R, F.obj.obj (Opposite.op (Φ.obj M)) ⟶ G.obj.obj (Opposite.op (Φ.obj M)) :=
      fun M => α.hom.app (Opposite.op M)
    let βApp : ∀ N : (ModFP S)ᵒᵖ, F.obj.obj N ⟶ G.obj.obj N := fun N =>
      F.obj.map (pMap N.unop (idxS N.unop)).op ≫
        αApp (presObj (idxS N.unop)) ≫
        G.obj.map (secS N.unop).op
    have hβ_univ : ∀ (N : ModFP S)
        (i : PresIdx (R := R) ((ModuleCat.restrictScalars.{u} φ).obj N.obj)),
        βApp (Opposite.op N) ≫ G.obj.map (pMap N i).op =
          F.obj.map (pMap N i).op ≫ αApp (presObj i) := by
      intro N i
      obtain ⟨j, h₁, h₂⟩ := exists_ge_ge i (idxS N)
      let g₁ : (Φ.obj (presObj i)).obj ⟶ (Φ.obj (presObj j)).obj :=
        (pMap N i).hom ≫ (secS N).hom ≫ φ_!.map (presMap h₂)
      let g₂ : (Φ.obj (presObj i)).obj ⟶ (Φ.obj (presObj j)).obj :=
        φ_!.map (presMap h₁)
      have hg : g₁ ≫ extEval φ φ_! adj N.obj j = g₂ ≫ extEval φ φ_! adj N.obj j := by
        let s0 : N.obj ⟶ φ_!.obj (presObj (idxS N)).obj := (secS N).hom
        have hs0 : s0 ≫ extEval φ φ_! adj N.obj (idxS N) = 𝟙 N.obj := hsecS N
        change (extEval φ φ_! adj N.obj i ≫ s0 ≫ φ_!.map (presMap h₂)) ≫
            extEval φ φ_! adj N.obj j =
          φ_!.map (presMap h₁) ≫ extEval φ φ_! adj N.obj j
        rw [Category.assoc, Category.assoc, extMap_eval, hs0, Category.comp_id, extMap_eval]
      obtain ⟨k, hjk, hkeq⟩ := exists_equalize_ext φ φ_! adj N.obj (Φ.obj (presObj i)) g₁ g₂ hg
      let w₁ : presObj i ⟶ presObj k := ⟨presMap (h₁.trans hjk)⟩
      let w₂ : presObj (idxS N) ⟶ presObj k := ⟨presMap (h₂.trans hjk)⟩
      have hw₁ : Φ.map w₁ ≫ pMap N k = pMap N i :=
        InducedCategory.hom_ext (extMap_eval φ φ_! adj N.obj (h₁.trans hjk))
      have hw₂ : Φ.map w₂ ≫ pMap N k = pMap N (idxS N) :=
        InducedCategory.hom_ext (extMap_eval φ φ_! adj N.obj (h₂.trans hjk))
      have hcomm : pMap N i ≫ secS N ≫ Φ.map w₂ = Φ.map w₁ := by
        apply InducedCategory.hom_ext
        have hcomp₁ : φ_!.map (presMap h₁) ≫ φ_!.map (presMap hjk) =
            φ_!.map (presMap (h₁.trans hjk)) := by
          rw [← φ_!.map_comp, presMap_comp]
        have hcomp₂ : φ_!.map (presMap h₂) ≫ φ_!.map (presMap hjk) =
            φ_!.map (presMap (h₂.trans hjk)) := by
          rw [← φ_!.map_comp, presMap_comp]
        let s0 : N.obj ⟶ φ_!.obj (presObj (idxS N)).obj := (secS N).hom
        change (pMap N i).hom ≫ s0 ≫ φ_!.map (presMap (h₂.trans hjk)) = φ_!.map (presMap (h₁.trans hjk))
        rw [← hcomp₁, ← hcomp₂, ← Category.assoc s0, ← Category.assoc (pMap N i).hom]
        exact hkeq
      have hnat₁ : F.obj.map (Φ.map w₁).op ≫ αApp (presObj i) =
          αApp (presObj k) ≫ G.obj.map (Φ.map w₁).op := α.hom.naturality w₁.op
      have hnat₂ : F.obj.map (Φ.map w₂).op ≫ αApp (presObj (idxS N)) =
          αApp (presObj k) ≫ G.obj.map (Φ.map w₂).op := α.hom.naturality w₂.op
      calc βApp (Opposite.op N) ≫ G.obj.map (pMap N i).op
          = F.obj.map (pMap N (idxS N)).op ≫ αApp (presObj (idxS N)) ≫
              G.obj.map (pMap N i ≫ secS N).op := by
            dsimp only [βApp]
            rw [Category.assoc, Category.assoc, ← G.obj.map_comp, ← op_comp]
        _ = F.obj.map (pMap N k).op ≫ F.obj.map (Φ.map w₂).op ≫
              αApp (presObj (idxS N)) ≫ G.obj.map (pMap N i ≫ secS N).op := by
            rw [← hw₂, op_comp, F.obj.map_comp, Category.assoc]
        _ = F.obj.map (pMap N k).op ≫ αApp (presObj k) ≫
              G.obj.map (Φ.map w₂).op ≫ G.obj.map (pMap N i ≫ secS N).op := by
            rw [← Category.assoc (F.obj.map (Φ.map w₂).op), hnat₂, Category.assoc]
        _ = F.obj.map (pMap N k).op ≫ αApp (presObj k) ≫
              G.obj.map (pMap N i ≫ secS N ≫ Φ.map w₂).op := by
            rw [← G.obj.map_comp, ← op_comp, Category.assoc]
        _ = F.obj.map (pMap N k).op ≫ αApp (presObj k) ≫
              G.obj.map (Φ.map w₁).op := by
            rw [hcomm]
        _ = F.obj.map (pMap N k).op ≫ F.obj.map (Φ.map w₁).op ≫
              αApp (presObj i) := by
            rw [← hnat₁]
        _ = F.obj.map (pMap N i).op ≫ αApp (presObj i) := by
            rw [← Category.assoc, ← F.obj.map_comp, ← op_comp, hw₁]
    let βNat : F.obj ⟶ G.obj :=
      { app := βApp
        naturality := fun {N₂ N₁} f => by
          let i₀ := idxS N₁.unop
          have hsp : secS N₁.unop ≫ pMap N₁.unop i₀ = 𝟙 N₁.unop :=
            InducedCategory.hom_ext (hsecS N₁.unop)
          have hmono : ∀ u v : F.obj.obj N₂ ⟶ G.obj.obj N₁,
              u ≫ G.obj.map (pMap N₁.unop i₀).op = v ≫ G.obj.map (pMap N₁.unop i₀).op → u = v := by
            intro u v huv
            calc u = u ≫ G.obj.map (secS N₁.unop ≫ pMap N₁.unop i₀).op := by
                  rw [hsp, op_id, G.obj.map_id, Category.comp_id]
              _ = (u ≫ G.obj.map (pMap N₁.unop i₀).op) ≫ G.obj.map (secS N₁.unop).op := by
                  rw [op_comp, G.obj.map_comp, Category.assoc]
              _ = (v ≫ G.obj.map (pMap N₁.unop i₀).op) ≫ G.obj.map (secS N₁.unop).op := by
                  rw [huv]
              _ = v := by
                  rw [Category.assoc, ← G.obj.map_comp, ← op_comp, hsp, op_id, G.obj.map_id,
                    Category.comp_id]
          apply hmono
          obtain ⟨j, hR, hhR⟩ := exists_factor_R_cat
            ((ModuleCat.restrictScalars.{u} φ).obj N₂.unop.obj) (presObj i₀)
            (presEval i₀ ≫ (ModuleCat.restrictScalars.{u} φ).map f.unop.hom)
          let hFP' : presObj i₀ ⟶ presObj j := ⟨hR⟩
          have hfac : Φ.map hFP' ≫ pMap N₂.unop j = pMap N₁.unop i₀ ≫ f.unop := by
            apply InducedCategory.hom_ext
            apply (adj.homEquiv (presObj i₀).obj N₂.unop.obj).injective
            change adj.homEquiv (presObj i₀).obj N₂.unop.obj (φ_!.map hR ≫ extEval φ φ_! adj N₂.unop.obj j) =
              adj.homEquiv (presObj i₀).obj N₂.unop.obj (extEval φ φ_! adj N₁.unop.obj i₀ ≫ f.unop.hom)
            rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
            dsimp only [extEval]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hhR
          have hnat : F.obj.map (Φ.map hFP').op ≫ αApp (presObj i₀) =
              αApp (presObj j) ≫ G.obj.map (Φ.map hFP').op := α.hom.naturality hFP'.op
          calc (F.obj.map f ≫ βApp N₁) ≫ G.obj.map (pMap N₁.unop i₀).op
              = F.obj.map f ≫ F.obj.map (pMap N₁.unop i₀).op ≫
                  αApp (presObj i₀) := by
                rw [Category.assoc, hβ_univ N₁.unop i₀]
            _ = F.obj.map (pMap N₁.unop i₀ ≫ f.unop).op ≫
                  αApp (presObj i₀) := by
                rw [← Category.assoc, ← F.obj.map_comp]
                rfl
            _ = F.obj.map (pMap N₂.unop j).op ≫ F.obj.map (Φ.map hFP').op ≫
                  αApp (presObj i₀) := by
                rw [← hfac, op_comp, F.obj.map_comp, Category.assoc]
            _ = F.obj.map (pMap N₂.unop j).op ≫ αApp (presObj j) ≫
                  G.obj.map (Φ.map hFP').op := by
                rw [hnat]
            _ = (βApp N₂ ≫ G.obj.map (pMap N₂.unop j).op) ≫ G.obj.map (Φ.map hFP').op := by
                rw [← Category.assoc, ← hβ_univ N₂.unop j]
            _ = (βApp N₂ ≫ G.obj.map f) ≫ G.obj.map (pMap N₁.unop i₀).op := by
                rw [Category.assoc, ← G.obj.map_comp, ← op_comp, hfac, op_comp, G.obj.map_comp,
                  ← Category.assoc]
                rfl }
    refine ⟨⟨βNat⟩, ?_⟩
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext M
    obtain ⟨i, tR, htR⟩ := exists_factor_R_cat
      ((ModuleCat.restrictScalars.{u} φ).obj (Φ.obj M.unop).obj) M.unop (adj.unit.app M.unop.obj)
    let tFP : M.unop ⟶ presObj i := ⟨tR⟩
    have htid : Φ.map tFP ≫ pMap (Φ.obj M.unop) i = 𝟙 (Φ.obj M.unop) := by
      apply InducedCategory.hom_ext
      apply (adj.homEquiv M.unop.obj (φ_!.obj M.unop.obj)).injective
      let eM : φ_!.obj (presObj i).obj ⟶ φ_!.obj M.unop.obj := extEval φ φ_! adj (Φ.obj M.unop).obj i
      have heM : adj.homEquiv (presObj i).obj (φ_!.obj M.unop.obj) eM = presEval i :=
        (adj.homEquiv (presObj i).obj (Φ.obj M.unop).obj).apply_symm_apply (presEval i)
      change adj.homEquiv M.unop.obj (φ_!.obj M.unop.obj) (φ_!.map tR ≫ eM) =
        adj.homEquiv M.unop.obj (φ_!.obj M.unop.obj) (𝟙 (φ_!.obj M.unop.obj))
      rw [adj.homEquiv_naturality_left, heM]
      have h1 : adj.homEquiv M.unop.obj (φ_!.obj M.unop.obj) (𝟙 (φ_!.obj M.unop.obj)) =
          adj.unit.app M.unop.obj := by
        rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      rw [h1]
      exact htR
    have hnat : F.obj.map (Φ.map tFP).op ≫ αApp M.unop =
        αApp (presObj i) ≫ G.obj.map (Φ.map tFP).op := α.hom.naturality tFP.op
    change βApp (Opposite.op (Φ.obj M.unop)) = αApp M.unop
    calc βApp (Opposite.op (Φ.obj M.unop))
        = βApp (Opposite.op (Φ.obj M.unop)) ≫ G.obj.map (Φ.map tFP ≫ pMap (Φ.obj M.unop) i).op := by
          rw [htid, op_id, G.obj.map_id, Category.comp_id]
      _ = (βApp (Opposite.op (Φ.obj M.unop)) ≫ G.obj.map (pMap (Φ.obj M.unop) i).op) ≫
            G.obj.map (Φ.map tFP).op := by
          rw [op_comp, G.obj.map_comp, ← Category.assoc]
      _ = F.obj.map (pMap (Φ.obj M.unop) i).op ≫ αApp (presObj i) ≫
            G.obj.map (Φ.map tFP).op := by
          rw [hβ_univ, Category.assoc]
      _ = F.obj.map (pMap (Φ.obj M.unop) i).op ≫ F.obj.map (Φ.map tFP).op ≫ αApp M.unop := by
          rw [← hnat]
      _ = F.obj.map (Φ.map tFP ≫ pMap (Φ.obj M.unop) i).op ≫ αApp M.unop := by
          rw [← Category.assoc, ← F.obj.map_comp, ← op_comp]
      _ = αApp M.unop := by
          rw [htid, op_id, F.obj.map_id, Category.id_comp]
  exact ⟨hFull, hFaith⟩

end FullFaithfulPresheaf

end OMA.P_mo_211517

theorem OMA.solution : type_of% @OMA.S_mo_211517.main := by
  intro R S _ _ φ φ_! adj
  have hFP : ∀ M : ModuleCat R,
      Module.FinitePresentation R M → Module.FinitePresentation S (φ_!.obj M) :=
    OMA.P_mo_211517.finitePresentation_extend φ φ_! adj
  have hAdd : φ_!.Additive := OMA.P_mo_211517.extend_additive φ φ_! adj
  refine ⟨hFP, hAdd, ?_⟩
  have hiff :
      ((OMA.S_mo_211517.restrictPresheaf φ_! hFP).Full ∧
        (OMA.S_mo_211517.restrictPresheaf φ_! hFP).Faithful) ↔
      CategoryTheory.IsIso adj.counit :=
    ⟨fun h => OMA.P_mo_211517.isIso_counit_of_full φ φ_! adj hFP h.1,
     fun h => by
       have := h
       exact OMA.P_mo_211517.full_and_faithful_of_isIso_counit φ φ_! adj hFP⟩
  refine ⟨hiff, fun Φ_! adjΦ => ?_⟩
  rw [← hiff]
  constructor
  · intro hIsoΦ
    have := hIsoΦ
    exact ⟨adjΦ.fullyFaithfulROfIsIsoCounit.full, adjΦ.fullyFaithfulROfIsIsoCounit.faithful⟩
  · rintro ⟨hFull, hFaith⟩
    have := hFull
    have := hFaith
    exact adjΦ.counit_isIso_of_R_fully_faithful
