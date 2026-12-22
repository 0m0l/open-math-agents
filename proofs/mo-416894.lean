import OMAStatements.S_mo_416894

open CategoryTheory Limits
open scoped ZeroObject
universe u v

namespace OMA.S_mo_416894.Proof
variable {R : Type u} [Ring R]

/-- Elements annihilated by every coefficient of the trace of the projective module. -/
private def torsion (P M : ModuleCat.{v} R) : Submodule R M where
  carrier := {x | ∀ (f : P →ₗ[R] R) p, f p • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact fun f p => by rw [smul_add, ha f p, hb f p, add_zero]
  smul_mem' := by
    intro r x hx f p
    let g : P →ₗ[R] R :=
      { toFun := fun y => f y * r
        map_add' := by intro a b; rw [map_add, add_mul]
        map_smul' := by intro a b; simp [smul_eq_mul, mul_assoc] }
    rw [smul_smul]
    exact hx g p

private lemma torsion_map {P M N : ModuleCat.{v} R} (f : M →ₗ[R] N) {x : M}
    (hx : x ∈ torsion P M) : f x ∈ torsion P N := by
  intro g p
  rw [← map_smul, hx g p, map_zero]

private lemma mem_torsion_iff_of_injective {P M N : ModuleCat.{v} R}
    (f : M →ₗ[R] N) (hf : Function.Injective f) {x : M} :
    f x ∈ torsion P N ↔ x ∈ torsion P M := by
  refine ⟨fun h g p => hf ?_, torsion_map f⟩
  rw [map_smul, h g p, map_zero]

private lemma linear_vanish_iff_torsion (P M : ModuleCat.{v} R) [Module.Projective R P] :
    (∀ g : P →ₗ[R] M, g = 0) ↔ torsion P M = ⊤ := by
  classical
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _ f p
    have e := LinearMap.congr_fun (h ((LinearMap.id.smulRight x).comp f)) p
    exact e
  · intro h g
    obtain ⟨s, hs⟩ := (Module.projective_def (R := R) (P := P)).mp inferInstance
    ext p
    rw [← hs p, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    change (∑ i ∈ (s p).support, g ((s p) i • i)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    have hi : g i ∈ torsion P M := h.symm ▸ Submodule.mem_top
    exact hi ((Finsupp.lapply i).comp s) p

private lemma quotient_torsion (P M : ModuleCat.{v} R) [Module.Projective R P] :
    torsion P (ModuleCat.of R (M ⧸ torsion P M)) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := (torsion P M).mkQ_surjective y
  rw [Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  intro f p
  have hh (g : P →ₗ[R] R) (q : P) : g q • x ∈ torsion P M := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (torsion P M).mkQ (g q • x) = 0
    rw [map_smul]
    exact hy g q
  obtain ⟨s, hs⟩ := (Module.projective_def (R := R) (P := P)).mp inferInstance
  rw [← hs p, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_smul]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_eq_mul, ← smul_smul]
  exact hh f i ((Finsupp.lapply i).comp s) p

private lemma exists_max_disjoint {I : ModuleCat.{v} R} (A B : Submodule R I)
    (h : Disjoint A B) : ∃ E, A ≤ E ∧ Maximal (fun S => Disjoint S B) E := by
  apply zorn_le_nonempty₀ {S : Submodule R I | Disjoint S B} _ A h
  intro c hc hchain z hz
  refine ⟨sSup c, Submodule.disjoint_def.mpr ?_, fun S hS => le_sSup hS⟩
  intro x hx hxB
  obtain ⟨S, hS, hxS⟩ := (Submodule.mem_sSup_of_directed ⟨z, hz⟩ hchain.directedOn).mp hx
  exact Submodule.disjoint_def.mp (hc hS) x hxS hxB

private lemma torsion_submodule (P I : ModuleCat.{v} R) (S : Submodule R I) :
    torsion P (ModuleCat.of R S) = (torsion P I).comap S.subtype := by
  ext x
  exact (mem_torsion_iff_of_injective (P := P) (M := ModuleCat.of R S) (N := I)
    S.subtype Subtype.val_injective).symm

private lemma mono_from_quotient {I N : ModuleCat.{v} R} {E J : Submodule R I}
    (hJ : Maximal (fun S => Disjoint S E) J) (g : I ⧸ J →ₗ[R] N)
    (hi : Function.Injective (g.comp (J.mkQ.comp E.subtype))) : Function.Injective g := by
  let K := LinearMap.ker (g.comp J.mkQ)
  have hKJ : J ≤ K := by
    intro x hx
    have : J.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    change g (J.mkQ x) = 0
    rw [this, map_zero]
  have hKE : Disjoint K E := Submodule.disjoint_def.mpr (fun x hx hxE => by
    have hh : (g.comp (J.mkQ.comp E.subtype)) ⟨x, hxE⟩ =
        (g.comp (J.mkQ.comp E.subtype)) 0 := by
      rw [map_zero]
      exact hx
    exact congrArg Subtype.val (hi hh))
  have he : K = J := le_antisymm (hJ.le_of_ge hKE hKJ) hKJ
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := J.mkQ_surjective y
  have : x ∈ K := hy
  have hmem : x ∈ J := he ▸ this
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-- A torsion-free module embeds in a torsion-free injective via maximal disjoint submodules. -/
private lemma exists_torsionfree_injective [Small.{v} R] (P M : ModuleCat.{v} R) [Module.Projective R P]
    (hM : torsion P M = ⊥) :
    ∃ (I : ModuleCat.{v} R) (f : M ⟶ I), Mono f ∧ Injective I ∧ torsion P I = ⊥ := by
  let ⟨d⟩ := EnoughInjectives.presentation M
  have hi : Function.Injective d.f := (ModuleCat.mono_iff_injective _).mp d.mono
  let A := d.f.hom.range
  have hA : Disjoint A (torsion P d.J) := Submodule.disjoint_def.mpr (fun x hx ht => by
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ torsion P M := (mem_torsion_iff_of_injective d.f.hom hi).mp ht
    rw [hM, Submodule.mem_bot] at hy
    simp [hy])
  obtain ⟨E, hAE, hE⟩ := exists_max_disjoint A (torsion P d.J) hA
  let e : ModuleCat.of R E ⟶ d.J := ModuleCat.ofHom E.subtype
  have hEt : torsion P (ModuleCat.of R E) = ⊥ := by
    rw [torsion_submodule]
    exact Submodule.disjoint_iff_comap_eq_bot.mp hE.prop
  obtain ⟨J, _, hJ⟩ := exists_max_disjoint (⊥ : Submodule R d.J) E disjoint_bot_left
  let Q := ModuleCat.of R (d.J ⧸ J)
  let q : d.J ⟶ Q := ModuleCat.ofHom J.mkQ
  have hj : Function.Injective (J.mkQ.comp E.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.disjoint_iff_comap_eq_bot.mp hJ.prop.symm
  let j : ModuleCat.of R E ⟶ Q := ModuleCat.ofHom (J.mkQ.comp E.subtype)
  have : Mono j := (ModuleCat.mono_iff_injective _).mpr hj
  have htj : Function.Injective ((torsion P Q).mkQ.comp (J.mkQ.comp E.subtype)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, eq_bot_iff]
    intro x hx
    change (J.mkQ.comp E.subtype) x ∈ torsion P Q at hx
    have h := (mem_torsion_iff_of_injective (P := P) (M := ModuleCat.of R E) (N := Q)
      (J.mkQ.comp E.subtype) hj).mp hx
    rwa [hEt] at h
  have hQ : torsion P Q = ⊥ :=
    by
      rw [← Submodule.ker_mkQ (torsion P Q)]
      exact LinearMap.ker_eq_bot.mpr (mono_from_quotient (N := ModuleCat.of R (Q ⧸ torsion P Q))
        hJ (torsion P Q).mkQ htj)
  let g := Injective.factorThru e j
  have hg (x : E) : g (j x) = x := by
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (Injective.comp_factorThru e j)) x
  have hgi : Function.Injective g.hom := mono_from_quotient (N := d.J) hJ g.hom (by
    intro x y h
    apply Subtype.ext
    exact (hg x).symm.trans (h.trans (hg y)))
  have hgr : Disjoint g.hom.range (torsion P d.J) := Submodule.disjoint_def.mpr (fun x hx ht => by
    obtain ⟨y, rfl⟩ := hx
    have hy := (mem_torsion_iff_of_injective g.hom hgi).mp ht
    rw [hQ, Submodule.mem_bot] at hy
    simp [hy])
  have hr : g.hom.range ≤ E := hE.le_of_ge hgr (fun x hx => ⟨j ⟨x, hx⟩, hg ⟨x, hx⟩⟩)
  let r : d.J ⟶ ModuleCat.of R E :=
    q ≫ ModuleCat.ofHom (g.hom.codRestrict E (fun y => hr ⟨y, rfl⟩))
  have hre : e ≫ r = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hg x
  have hEinj : Injective (ModuleCat.of R E) := by
    constructor
    intro X Y f m hm
    obtain ⟨l, hl⟩ := Injective.factors (f ≫ e) m
    exact ⟨l ≫ r, by rw [← Category.assoc, hl, Category.assoc, hre, Category.comp_id]⟩
  let f := ModuleCat.ofHom (d.f.hom.codRestrict E (fun x => hAE ⟨x, rfl⟩))
  exact ⟨_, f, (ModuleCat.mono_iff_injective _).mpr
    (fun _ _ hh => hi (congrArg Subtype.val hh)), hEinj, hEt⟩

open CategoryTheory.ObjectProperty

private lemma isZero_coyoneda_iff {C : Type*} [Category* C] [Preadditive C] (P X : C) :
    IsZero ((preadditiveCoyonedaObj P).obj X) ↔ ∀ f : P ⟶ X, f = 0 := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h f => h.elim f 0, fun h => ⟨fun f g => (h f).trans (h g).symm⟩⟩

private lemma kernel_iff_torsion (P M : ModuleCat.{v} R) [Module.Projective R P] :
    (preadditiveCoyonedaObj P).kernel M ↔ torsion P M = ⊤ := by
  change IsZero ((preadditiveCoyonedaObj P).obj M) ↔ _
  rw [isZero_coyoneda_iff, ← linear_vanish_iff_torsion]
  exact ⟨fun h g => ModuleCat.hom_ext_iff.mp (h (ModuleCat.ofHom g)),
    fun h g => ModuleCat.hom_ext (h g.hom)⟩

private lemma torsionfree_rightOrthogonal (P I : ModuleCat.{v} R) [Module.Projective R P]
    (hI : torsion P I = ⊥) : (preadditiveCoyonedaObj P).kernel.rightOrthogonal I := by
  intro M f hM
  apply ModuleCat.hom_ext
  ext x
  have h := torsion_map (P := P) f.hom (x := x)
    ((kernel_iff_torsion P M).mp hM ▸ Submodule.mem_top)
  simpa [hI] using h

/-- Quotient out the torsion radical before embedding in a torsion-free injective. -/
private lemma exists_modSerre_injection [Small.{v} R] (P M : ModuleCat.{v} R) [Module.Projective R P] :
    ∃ (I : ModuleCat.{v} R) (f : M ⟶ I),
      (preadditiveCoyonedaObj P).kernel.monoModSerre f ∧
        Injective I ∧ (preadditiveCoyonedaObj P).kernel.rightOrthogonal I := by
  let N := ModuleCat.of R (M ⧸ torsion P M)
  obtain ⟨I, j, hj, hI, ht⟩ := exists_torsionfree_injective P N (quotient_torsion P M)
  let f : M ⟶ I := ModuleCat.ofHom (torsion P M).mkQ ≫ j
  refine ⟨I, f, ?_, hI, torsionfree_rightOrthogonal P I ht⟩
  have hker : f.hom.ker = torsion P M := by
    change (j.hom.comp (torsion P M).mkQ).ker = _
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp hj)]
    exact Submodule.ker_mkQ _
  apply (preadditiveCoyonedaObj P).kernel.prop_of_iso (ModuleCat.kernelIsoKer f).symm
  rw [kernel_iff_torsion, torsion_submodule, hker, Submodule.comap_subtype_self]

section Serre
open Category
variable {C : Type*} [Category* C] [Abelian C] (T : ObjectProperty C) [T.IsSerreClass]

private lemma injective_isLocal {I : C} [Injective I] (hI : T.rightOrthogonal I) :
    T.isoModSerre.isLocal I := by
  intro X Y f hf
  refine ⟨fun a b eq => ?_, fun a => ?_⟩
  · have h : f ≫ (a - b) = 0 := by simpa [Preadditive.comp_sub] using sub_eq_zero.mpr eq
    have hh := cokernel.π_desc f (a - b) h
    have hz : cokernel.desc f (a - b) h = 0 := hI _ hf.2
    rw [hz, comp_zero] at hh
    exact sub_eq_zero.mp hh.symm
  · have h : kernel.ι f ≫ a = 0 := hI _ hf.1
    exact ⟨(ShortComplex.exact_kernel f).descToInjective a h,
      (ShortComplex.exact_kernel f).comp_descToInjective a h⟩

private lemma kernel_isLocal {I J : C} (g : I ⟶ J)
    (hI : T.isoModSerre.isLocal I) (hJ : T.isoModSerre.isLocal J) :
    T.isoModSerre.isLocal (kernel g) := by
  intro X Y f hf
  constructor
  · intro a b eq
    exact (cancel_mono (kernel.ι g)).mp ((hI f hf).1 (by
      simpa using (congrArg (fun k => k ≫ kernel.ι g) eq)))
  · intro a
    obtain ⟨b, hb⟩ := (hI f hf).2 (a ≫ kernel.ι g)
    change f ≫ b = _ at hb
    have hbg : b ≫ g = 0 := (hJ f hf).1 (by
      change f ≫ (b ≫ g) = f ≫ 0
      rw [← Category.assoc, hb]
      simp)
    exact ⟨kernel.lift g b hbg, (cancel_mono (kernel.ι g)).mp (by simpa using hb)⟩

private abbrev QuotientCat := T.isoModSerre.Localization
private abbrev quotientFunctor : C ⥤ QuotientCat T := T.isoModSerre.Q

open ObjectProperty.SerreClassLocalization in
/-- Approximate by two torsion-free injectives and take the kernel to obtain a local representative. -/
private lemma exists_local_equivalence
    (inj : ∀ X : C, ∃ (I : C) (f : X ⟶ I), T.monoModSerre f ∧
      Injective I ∧ T.rightOrthogonal I)
    (X : C) :
    ∃ (Y : C) (f : X ⟶ Y), T.isoModSerre.isLocal Y ∧
      IsIso ((quotientFunctor T).map f) := by
  let L := quotientFunctor T
  let := abelian L T
  have := preservesFiniteLimits L T
  have := preservesFiniteColimits L T
  obtain ⟨I, f, hf, hI, hIT⟩ := inj X
  let p := cokernel.π f
  obtain ⟨J, g, hg, hJ, hJT⟩ := inj (cokernel f)
  let Y := kernel (p ≫ g)
  let η : X ⟶ Y := kernel.lift (p ≫ g) f (by simp [p, ← Category.assoc])
  refine ⟨Y, η, kernel_isLocal T _ (injective_isLocal T hIT) (injective_isLocal T hJT), ?_⟩
  have hfm : Mono (L.map f) := (mono_map_iff L T f).2 hf
  have hgm : Mono (L.map g) := (mono_map_iff L T g).2 hg
  let S := ShortComplex.mk (L.map f) (L.map p) (by rw [← L.map_comp]; simp [p])
  have hS : S.Exact := (ShortComplex.exact_cokernel f).map L
  let _ : Mono S.f := hfm
  let _ : Mono (L.map g) := hgm
  let h₁ := isKernelCompMono hS.fIsKernel (L.map g) (h := L.map (p ≫ g)) (L.map_comp p g)
  let h₂ := KernelFork.mapIsLimit _ (kernelIsKernel (p ≫ g)) L
  let e : L.obj X ≅ L.obj Y := IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : e.hom = L.map η := by
    apply (cancel_mono (L.map (kernel.ι (p ≫ g)))).mp
    have hh := IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ WalkingParallelPair.zero
    change e.hom ≫ L.map (kernel.ι (p ≫ g)) = L.map f at hh
    exact hh.trans (by rw [← L.map_comp, kernel.lift_ι])
  rw [← he]
  exact e.isIso_hom

open MorphismProperty in
private lemma local_map_bijective {Y : C} (hY : T.isoModSerre.isLocal Y) (X : C) :
    Function.Bijective ((quotientFunctor T).map : (X ⟶ Y) → _) := by
  let L := quotientFunctor T
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · obtain ⟨Z, s, hs, eq⟩ := (map_eq_iff_precomp L T.isoModSerre a b).mp h
    exact (hY s hs).1 eq
  · obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction L T.isoModSerre a
    obtain ⟨g, hg⟩ := (hY φ.s φ.hs).2 φ.f
    exact ⟨g, by
      have := Localization.inverts L T.isoModSerre _ φ.hs
      apply (cancel_epi (L.map φ.s)).mp
      rw [← L.map_comp, RightFraction.map_s_comp_map]
      exact congrArg L.map hg⟩

private lemma quotient_hasLocalRepresentatives
    (inj : ∀ X : C, ∃ (I : C) (f : X ⟶ I), T.monoModSerre f ∧
      Injective I ∧ T.rightOrthogonal I)
    (B : QuotientCat T) :
    ∃ Y : C, T.isoModSerre.isLocal Y ∧ Nonempty ((quotientFunctor T).obj Y ≅ B) := by
  let L := quotientFunctor T
  obtain ⟨Y, f, hY, hf⟩ := exists_local_equivalence T inj (L.objPreimage B)
  exact ⟨Y, hY, ⟨(asIso (L.map f)).symm ≪≫ L.objObjPreimageIso B⟩⟩

private lemma quotient_exists_adjunction
    (inj : ∀ X : C, ∃ (I : C) (f : X ⟶ I), T.monoModSerre f ∧
      Injective I ∧ T.rightOrthogonal I) :
    ∃ (F : QuotientCat T ⥤ C) (adj : quotientFunctor T ⊣ F), IsIso adj.counit := by
  classical
  let L := quotientFunctor T
  choose Y hY e using quotient_hasLocalRepresentatives T inj
  let iso (B : QuotientCat T) := (e B).some
  let hom (X : C) (B : QuotientCat T) : (L.obj X ⟶ B) ≃ (X ⟶ Y B) :=
    ((iso B).symm.homToEquiv).trans (Equiv.ofBijective _ (local_map_bijective T (hY B) X)).symm
  have hn (X' X : C) (B : QuotientCat T) (f : X' ⟶ X) (g : L.obj X ⟶ B) :
      hom X' B (L.map f ≫ g) = f ≫ hom X B g := by
    apply (local_map_bijective T (hY B) X').1
    have hh (X : C) (g : L.obj X ⟶ B) : L.map (hom X B g) = g ≫ (iso B).inv :=
      (Equiv.ofBijective _ (local_map_bijective T (hY B) X)).apply_symm_apply _
    rw [hh, L.map_comp, hh, Category.assoc]
  let adj := Adjunction.adjunctionOfEquivRight hom hn
  have h (B : QuotientCat T) : IsIso (adj.counit.app B) := by
    have hc : adj.counit.app B = (iso B).hom := by
      change (hom (Y B) B).symm (𝟙 _) = _
      simp [hom]
      exact Category.id_comp _
    rw [hc]
    infer_instance
  exact ⟨_, adj, NatIso.isIso_of_isIso_app _⟩

open ObjectProperty.SerreClassLocalization in
private lemma quotient_enoughInjectives
    (inj : ∀ X : C, ∃ (I : C) (f : X ⟶ I), T.monoModSerre f ∧
      Injective I ∧ T.rightOrthogonal I) : EnoughInjectives (QuotientCat T) := by
  let L := quotientFunctor T
  have hL := preservesMonomorphisms L T
  constructor
  intro B
  obtain ⟨I, f, hf, hI, hIperp⟩ := inj (L.objPreimage B)
  have hfm : Mono (L.map f) := (mono_map_iff L T f).2 hf
  let hIloc := injective_isLocal T hIperp
  refine ⟨⟨L.obj I, ?_, (L.objObjPreimageIso B).inv ≫ L.map f, inferInstance⟩⟩
  constructor
  intro X Y a m hm
  obtain ⟨A, B, p, hp, ⟨e⟩⟩ := (mono_iff L T m).mp hm
  obtain ⟨a', ha⟩ := (local_map_bijective T hIloc A).2 (e.hom.left ≫ a)
  refine ⟨e.inv.right ≫ L.map (Injective.factorThru a' p), ?_⟩
  rw [← cancel_epi e.hom.left]
  calc
    e.hom.left ≫ m ≫ e.inv.right ≫ L.map (Injective.factorThru a' p) =
        L.map p ≫ L.map (Injective.factorThru a' p) := by
          have hw : L.map p ≫ e.hom.right = e.hom.left ≫ m := e.hom.w.symm
          rw [← Category.assoc, ← hw, Category.assoc]
          simp
    _ = e.hom.left ≫ a := by rw [← L.map_comp, Injective.comp_factorThru, ha]

end Serre

private lemma subsingleton_iff_all_zero (A : Type*) [Zero A] :
    Subsingleton A ↔ ∀ a : A, a = 0 :=
  ⟨fun h a => h.elim a 0, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩

section Projective
open Category HomologicalComplex DerivedCategory CochainComplex.HomComplex
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Maps from a shifted projective stalk are detected by the corresponding cohomology. -/
private lemma stalk_subsingleton_iff (P : C) [Projective P] (K : CochainComplex C ℤ) (n : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor C 0).obj P ⟶ (Q.obj K)⟦n⟧) ↔
      Subsingleton (P ⟶ K.homology n) := by
  let S := (CochainComplex.singleFunctor C 0).obj P
  have hProj (i : ℤ) : Projective (S.X i) := by
    change Projective (((HomologicalComplex.single C (.up ℤ) 0).obj P).X i)
    infer_instance
  have hS : S.IsKProjective := CochainComplex.isKProjective_of_projective S 0
  let H := HomotopyCategory.quotient C (.up ℤ)
  let e₁ := Equiv.ofBijective _ (CohomologyClass.toHom_bijective S K n)
  let e₂ := Equiv.ofBijective _ (CochainComplex.IsKProjective.Qh_map_bijective S (H.obj (K⟦n⟧)))
  let e₃ := Iso.homCongr ((quotientCompQhIso C).app S)
    ((quotientCompQhIso C).app (K⟦n⟧) ≪≫ (Q.commShiftIso n).app K)
  let e : CohomologyClass S K n ≃ ((DerivedCategory.singleFunctor C 0).obj P ⟶ (Q.obj K)⟦n⟧) :=
    e₁.trans (e₂.trans e₃)
  rw [← e.subsingleton_congr, subsingleton_iff_all_zero, subsingleton_iff_all_zero]
  constructor
  · intro h f
    let a := Projective.factorThru f (K.homologyπ n)
    let z := Cocycle.fromSingleMk (a ≫ K.iCycles n) (zero_add n) (n + 1) rfl (by simp)
    have hz := (CohomologyClass.mk_eq_zero_iff z).1 (h (CohomologyClass.mk z))
    obtain ⟨b, hb⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff
      (a ≫ K.iCycles n) (zero_add n) (n + 1) rfl (by simp) (n - 1) (by lia)).1 hz
    have hab : a = b ≫ K.toCycles (n - 1) n := (cancel_mono (K.iCycles n)).1 (by simpa using hb.symm)
    rw [← Projective.factorThru_comp f (K.homologyπ n)]
    change a ≫ _ = 0
    simp [hab]
  · intro h x
    obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective x
    obtain ⟨a, ha, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
    let b := K.liftCycles a (n + 1) (by simp) ha
    let s := ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n) (by simp)
    have hs : s.Exact := ShortComplex.exact_of_g_is_cokernel _
      (K.homologyIsCokernel (n - 1) n (by simp))
    let c := hs.liftFromProjective b (h (b ≫ K.homologyπ n))
    have hc : c ≫ K.toCycles (n - 1) n = b :=
      hs.liftFromProjective_comp b (h (b ≫ K.homologyπ n))
    exact (CohomologyClass.mk_eq_zero_iff _).2 ((Cocycle.fromSingleMk_mem_coboundaries_iff
      a (zero_add n) (n + 1) rfl ha (n - 1) (by lia)).2
        ⟨c, by rw [← K.toCycles_i, ← Category.assoc, hc, liftCycles_i]⟩)

private lemma stalk_subsingleton_iff_derived (P : C) [Projective P] (X : DerivedCategory C) (n : ℤ) :
    Subsingleton ((DerivedCategory.singleFunctor C 0).obj P ⟶ X⟦n⟧) ↔
      Subsingleton (P ⟶ (homologyFunctor C n).obj X) := by
  let e := (Q (C := C)).objObjPreimageIso X
  exact ((Iso.homToEquiv ((shiftFunctor (DerivedCategory C) n).mapIso e)).subsingleton_congr).symm.trans
    ((stalk_subsingleton_iff P (Q.objPreimage X) n).trans
      ((Iso.homToEquiv ((homologyFunctorFactors C n).symm.app _ ≪≫
        (homologyFunctor C n).mapIso e)).subsingleton_congr))

end Projective
section Derived
open Category Pretriangulated Triangulated DerivedCategory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {G : C ⥤ D} {F : D ⥤ C} [G.Additive] [F.Additive]

private abbrev onComplex (H : C ⥤ D) [H.Additive] : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
  H.mapHomologicalComplex (.up ℤ)

private def unitOnComplex (a : G ⊣ F) (K : CochainComplex C ℤ) :
    K ⟶ (onComplex F).obj ((onComplex G).obj K) where
  f n := a.unit.app (K.X n)
  comm' i j _ := (a.unit.naturality (K.d i j)).symm

private def counitOnComplex (a : G ⊣ F) (J : CochainComplex D ℤ) :
    (onComplex G).obj ((onComplex F).obj J) ⟶ J where
  f n := a.counit.app (J.X n)
  comm' i j _ := (a.counit.naturality (J.d i j)).symm

private lemma transpose_comp (a : G ⊣ F) {K : CochainComplex C ℤ} {J : CochainComplex D ℤ}
    (f : (onComplex G).obj K ⟶ J) :
    (onComplex G).map (unitOnComplex a K ≫ (onComplex F).map f) ≫ counitOnComplex a J = f := by
  ext n
  change G.map (a.unit.app (K.X n) ≫ F.map (f.f n)) ≫ a.counit.app (J.X n) = f.f n
  let g : G.obj (K.X n) ⟶ J.X n := f.f n
  have h := (a.homEquiv (K.X n) (J.X n)).symm_apply_apply g
  rw [a.homEquiv_counit, a.homEquiv_unit] at h
  exact h

private lemma comp_transpose (a : G ⊣ F) {K : CochainComplex C ℤ} {J : CochainComplex D ℤ}
    (f : K ⟶ (onComplex F).obj J) :
    unitOnComplex a K ≫ (onComplex F).map ((onComplex G).map f ≫ counitOnComplex a J) = f := by
  ext n
  change a.unit.app (K.X n) ≫ F.map (G.map (f.f n) ≫ a.counit.app (J.X n)) = f.f n
  let g : K.X n ⟶ F.obj (J.X n) := f.f n
  have h := (a.homEquiv (K.X n) (J.X n)).apply_symm_apply g
  rw [a.homEquiv_unit, a.homEquiv_counit] at h
  exact h

variable [HasDerivedCategory C] [HasDerivedCategory D]

private lemma q_map_surjective (K J : CochainComplex C ℤ) [J.IsKInjective] :
    Function.Surjective (Q.map : (K ⟶ J) → _) := by
  let H := HomotopyCategory.quotient C (.up ℤ)
  let e := quotientCompQhIso C
  intro f
  obtain ⟨s, hs⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (H.obj K) J).2
    (e.hom.app K ≫ f ≫ e.inv.app J)
  obtain ⟨g, rfl⟩ := H.map_surjective s
  have hn := e.hom.naturality g
  change Qh.map (H.map g) ≫ e.hom.app J = e.hom.app K ≫ Q.map g at hn
  refine ⟨g, (cancel_epi (e.hom.app K)).1 ?_⟩
  rw [← hn, hs]
  simp

private lemma nullHomotopy_of_q_map_zero {K J : CochainComplex C ℤ} [J.IsKInjective]
    {f : K ⟶ J} (hf : Q.map f = 0) : Nonempty (Homotopy f 0) := by
  let H := HomotopyCategory.quotient C (.up ℤ)
  let e := quotientCompQhIso C
  apply (HomotopyCategory.quotient_map_eq_zero_iff f).mp
  apply (CochainComplex.IsKInjective.Qh_map_bijective (H.obj K) J).1
  have hn := e.hom.naturality f
  change Qh.map (H.map f) ≫ e.hom.app J = e.hom.app K ≫ Q.map f at hn
  have hz : Qh.map (H.map f) = 0 := (cancel_mono (e.hom.app J)).mp (by rw [hn, hf]; simp)
  simpa [H] using hz

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private abbrev leftClass (n : ℤ) : ObjectProperty (DerivedCategory C) :=
  ((DerivedCategory.TStructure.t (C := D)).le n).inverseImage G.mapDerivedCategory

omit [HasDerivedCategory C] [HasDerivedCategory D] in
private lemma mappedKInjective (a : G ⊣ F) (J : CochainComplex D ℤ) [J.IsStrictlyGE 1]
    [∀ n, Injective (J.X n)] : ((onComplex F).obj J).IsKInjective := by
  have hF := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  have h (n : ℤ) : Injective (((onComplex F).obj J).X n) := F.injective_obj _
  have hJ : ((onComplex F).obj J).IsStrictlyGE 1 :=
    (((onComplex F).obj J).isStrictlyGE_iff 1).2
      (fun i hi => F.map_isZero (J.isZero_of_isStrictlyGE 1 i hi))
  exact CochainComplex.isKInjective_of_injective _ 1

/-- Bounded below injective complexes lift through the right adjoint and detect orthogonality. -/
private lemma mappedJ_rightOrthogonal (a : G ⊣ F) (J : CochainComplex D ℤ)
    [J.IsStrictlyGE 1] [∀ n, Injective (J.X n)] :
    (leftClass (G := G) 0).rightOrthogonal (Q.obj ((onComplex F).obj J)) := by
  intro X f hX
  let K := (Q (C := C)).objPreimage X
  let e := (Q (C := C)).objObjPreimageIso X
  have hI := mappedKInjective a J
  obtain ⟨g, hg⟩ := q_map_surjective K ((onComplex F).obj J) (e.hom ≫ f)
  let s := (onComplex G).map g ≫ counitOnComplex a J
  let t := DerivedCategory.TStructure.t (C := D)
  have hK : t.le 0 (Q.obj ((onComplex G).obj K)) := by
    exact (t.le 0).prop_of_iso
      ((G.mapDerivedCategory.mapIso e).symm ≪≫ G.mapDerivedCategoryFactors.app K) hX
  have hJ : t.ge 1 (Q.obj J) := ⟨J, Iso.refl _, inferInstance⟩
  have hq : Q.map s = 0 := t.zero' _ hK hJ
  have hj := CochainComplex.isKInjective_of_injective J 1
  obtain ⟨hn⟩ := nullHomotopy_of_q_map_zero hq
  have hg0 : Q.map g = 0 := by
    have H := (F.mapHomotopy hn).compLeft (unitOnComplex a K)
    have H' : Homotopy g 0 := by
      simpa only [s, comp_transpose, Functor.map_zero, comp_zero] using H
    simpa using DerivedCategory.Q_map_eq_of_homotopy C H'
  apply (cancel_epi e.hom).mp
  rw [← hg, hg0, comp_zero]

/-- Lift the positive standard truncation of the image of the complex and take its fiber. -/
private lemma truncation_triangle (a : G ⊣ F) [IsIso a.counit] [EnoughInjectives D]
    (X : DerivedCategory C) :
    ∃ A B : DerivedCategory C, leftClass (G := G) 0 A ∧
      (leftClass (G := G) 0).rightOrthogonal B ∧
      ∃ (f : A ⟶ X) (g : X ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang _ := by
  let K := (Q (C := C)).objPreimage X
  let x := (Q (C := C)).objObjPreimageIso X
  let L := (onComplex G).obj K
  obtain ⟨J, j, hj, hJ, hJge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (L.truncGE 1) 1
  let q := L.πTruncGE 1 ≫ j
  let s := unitOnComplex a K ≫ (onComplex F).map q
  let B := Q.obj ((onComplex F).obj J)
  let m : X ⟶ B := x.inv ≫ Q.map s
  obtain ⟨A, f, h, ht⟩ := distinguished_cocone_triangle₁ m
  refine ⟨A, B, ?_, mappedJ_rightOrthogonal a J, f, m, h, ht⟩
  have hci (n : ℤ) : IsIso ((counitOnComplex a J).f n) := by
    change IsIso (a.counit.app (J.X n))
    infer_instance
  have hc := HomologicalComplex.Hom.isIso_of_components (counitOnComplex a J)
  let g := G.mapDerivedCategory
  let e := G.mapDerivedCategoryFactors
  let y : g.obj B ≅ Q.obj J :=
    e.app ((onComplex F).obj J) ≪≫ (Q (C := D)).mapIso (asIso (counitOnComplex a J))
  have hmy : g.map m ≫ y.hom = g.map x.inv ≫ e.hom.app K ≫ Q.map q := by
    change g.map (x.inv ≫ Q.map s) ≫
      e.hom.app _ ≫ Q.map (counitOnComplex a J) = _
    rw [Functor.map_comp, Category.assoc, G.mapDerivedCategoryFactors_hom_naturality_assoc,
      ← Q.map_comp, transpose_comp]
  have hm (n : ℤ) (hn : 0 < n) : IsIso ((DerivedCategory.homologyFunctor D n).map (g.map m)) := by
    let H := DerivedCategory.homologyFunctor D n
    have hq : QuasiIsoAt q n := by
      have := L.quasiIsoAt_πTruncGE 1 n (by lia)
      dsimp [q]
      infer_instance
    have hz : IsIso (H.map (Q.map q)) := by
      apply (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors D n) q).2
      change IsIso (HomologicalComplex.homologyMap q n)
      infer_instance
    have hcomp : IsIso (H.map (g.map m ≫ y.hom)) := by
      rw [hmy, Functor.map_comp, Functor.map_comp]
      infer_instance
    rw [Functor.map_comp] at hcomp
    exact IsIso.of_isIso_comp_right _ (H.map y.hom)
  have hme (n : ℤ) (hn : 0 ≤ n) :
      Epi ((DerivedCategory.homologyFunctor D n).map (g.map m)) := by
    by_cases hpos : 0 < n
    · have := hm n hpos
      infer_instance
    · have hz : IsZero ((DerivedCategory.homologyFunctor D n).obj (Q.obj J)) :=
        ((DerivedCategory.isGE_iff (Q.obj J) 1).mp
          (show (Q.obj J).IsGE 1 from ⟨J, Iso.refl _, hJge⟩)) n (by lia)
      exact (hz.of_iso ((DerivedCategory.homologyFunctor D n).mapIso y)).epi _
  change (DerivedCategory.TStructure.t (C := D)).le 0 (g.obj A)
  apply (((DerivedCategory.TStructure.t (C := D)).le_iff_isLE (g.obj A) 0).trans
    (DerivedCategory.isLE_iff (g.obj A) 0)).2
  intro n hn
  let T := g.mapTriangle.obj (Triangle.mk f m h)
  have hT := g.map_distinguished _ ht
  have hδ := (HomologySequence.epi_homologyMap_mor₂_iff T hT (n - 1) n (by lia)).mp
    (hme (n - 1) (by lia))
  have hf := (HomologySequence.mono_homologyMap_mor₂_iff T hT n).mp (by
    change Mono ((DerivedCategory.homologyFunctor D n).map (g.map m))
    have := hm n hn
    infer_instance)
  exact ((HomologySequence.exact₁ T hT (n - 1) n (by lia)).isZero_X₂_iff).mpr ⟨hδ, hf⟩

private noncomputable def pullbackTStructure (a : G ⊣ F) [IsIso a.counit]
    [EnoughInjectives D] : TStructure (DerivedCategory C) := by
  let U := leftClass (G := G) 0
  let V := U.rightOrthogonal
  let t := DerivedCategory.TStructure.t (C := D)
  let g := G.mapDerivedCategory
  have shiftLeft (n a n' : ℤ) (h : a + n' = n) (X : DerivedCategory C)
      (hX : leftClass (G := G) n X) : leftClass (G := G) n' (X⟦a⟧) :=
    (t.le n').prop_of_iso ((g.commShiftIso a).symm.app X) (t.le_shift n a n' h _ hX)
  have U1 (X : DerivedCategory C) (hX : U X) : U (X⟦(1 : ℤ)⟧) :=
    t.le_monotone (show (-1 : ℤ) ≤ 0 by decide) _ (shiftLeft 0 1 (-1) (by decide) X hX)
  have V1 : V.shift ((1 : ℤ) - 1) = V := by simp
  refine {
    le := leftClass (G := G)
    ge := fun n => V.shift (n - 1)
    le_shift := shiftLeft
    ge_shift := ?_
    zero' := ?_
    le_zero_le := fun X hX => t.le_zero_le (g.obj X) hX
    ge_one_le := ?_
    exists_triangle_zero_one := ?_ }
  · intro n a n' hn X hX
    exact V.prop_of_iso ((shiftFunctorAdd' _ a (n' - 1) (n - 1) (by lia)).app X) hX
  · intro X Y f hX hY
    rw [V1] at hY
    exact hY f hX
  · intro Y hY
    rw [V1] at hY
    intro X f hX
    have : (shiftEquiv (DerivedCategory C) (1 : ℤ)).functor.Additive :=
      inferInstanceAs ((shiftFunctor (DerivedCategory C) (1 : ℤ)).Additive)
    let e := ((shiftEquiv (DerivedCategory C) (1 : ℤ)).toAdjunction).homAddEquiv X Y
    exact e.symm.injective ((hY (e.symm f) (U1 X hX)).trans (map_zero e.symm).symm)
  · intro X
    obtain ⟨A, B, hA, hB, f, m, h, ht⟩ := truncation_triangle a X
    exact ⟨A, B, hA, V1.symm ▸ hB, f, m, h, ht⟩

private noncomputable def homologyImageIso (X : DerivedCategory C) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).obj (G.mapDerivedCategory.obj X) ≅
      G.obj ((DerivedCategory.homologyFunctor C n).obj X) := by
  let K := (Q (C := C)).objPreimage X
  let e := (Q (C := C)).objObjPreimageIso X
  let H := DerivedCategory.homologyFunctor D n
  exact H.mapIso ((G.mapDerivedCategory.mapIso e).symm ≪≫ G.mapDerivedCategoryFactors.app K) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app _ ≪≫
    (K.sc n).mapHomologyIso G ≪≫
    G.mapIso ((DerivedCategory.homologyFunctorFactors C n).symm.app K ≪≫
      (DerivedCategory.homologyFunctor C n).mapIso e)

end Derived

open OMA.S_mo_416894 ObjectProperty.SerreClassLocalization

private lemma solution_aux {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{max u v} R)]
    (P : ModuleCat.{max u v} R) [Module.Projective R P] :
    ∃ t : Triangulated.TStructure (DerivedCategory (ModuleCat.{max u v} R)),
      t.le 0 = positiveOrthogonal P ∧
      t.ge 0 = (positiveOrthogonal P).rightOrthogonal.shift (-1 : ℤ) := by
  let T := (preadditiveCoyonedaObj P).kernel
  let L := quotientFunctor T
  let _ := abelian L T
  have := preservesFiniteLimits L T
  have := preservesFiniteColimits L T
  have := quotient_enoughInjectives T (fun X => exists_modSerre_injection P X)
  obtain ⟨F, a, ha⟩ := quotient_exists_adjunction T (fun X => exists_modSerre_injection P X)
  have := a.right_adjoint_additive
  let _ := HasDerivedCategory.standard (QuotientCat T)
  let t := pullbackTStructure a
  have h : leftClass (G := L) 0 = positiveOrthogonal P := by
    ext X
    change (DerivedCategory.TStructure.t (C := QuotientCat T)).le 0 (L.mapDerivedCategory.obj X) ↔ _
    refine (((DerivedCategory.TStructure.t (C := QuotientCat T)).le_iff_isLE
      (L.mapDerivedCategory.obj X) 0).trans (DerivedCategory.isLE_iff _ 0)).trans ?_
    change (∀ (n : ℤ) (_ : 0 < n), IsZero _) ↔ ∀ (n : ℤ) (_ : 0 < n), _
    refine forall_congr' (fun n => imp_congr_right (fun _ => ?_))
    rw [← subsingleton_iff_all_zero, stalk_subsingleton_iff_derived,
      subsingleton_iff_all_zero, ← isZero_coyoneda_iff]
    let e := homologyImageIso (G := L) X n
    exact ⟨fun h => (isZero_obj_iff L T _).1 (h.of_iso e.symm),
      fun h => ((isZero_obj_iff L T _).2 h).of_iso e⟩
  refine ⟨t, h, ?_⟩
  change (leftClass (G := L) 0).rightOrthogonal.shift ((0 : ℤ) - 1) = _
  rw [h]
  rfl

end OMA.S_mo_416894.Proof

theorem OMA.solution : type_of% @OMA.S_mo_416894.main := by
  intro R _ P _
  let _ := HasDerivedCategory.standard (ModuleCat R)
  exact OMA.S_mo_416894.Proof.solution_aux P
