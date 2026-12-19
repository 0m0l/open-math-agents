import OMAStatements.S_mo_168082

-- Crux: For every open W ⊆ ℝ with 0 ∈ W and every locally constant
-- f : W ∩ (0, ∞) → ℚ, there exist x ∈ W ∩ (0, ∞) and j : ℤ such that
-- x⁻¹ = (j : ℝ) and f(x) ≠ (j : ℚ).
-- This uses the reciprocal sequence from Schapira, An Introduction to Sheaves
-- on Grothendieck Topologies, Exercise 5.8.

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace Set Filter
open scoped Topology

universe u v w

noncomputable section

private lemma quotientInjective {C : Type v} [Category.{w} C] [Abelian C]
    (hv : ∀ (Y G : C) (i : ℕ), 1 < i →
      letI := HasExt.standard C
      Subsingleton (Ext Y G i))
    {G I : C} [Injective I] (j : G ⟶ I) [Mono j] :
    Injective (cokernel j) := by
  letI := HasExt.standard C
  have hG : HasInjectiveDimensionLT G 2 := by
    apply HasInjectiveDimensionLT.mk
    intro i hi Y e
    exact (hv Y G i hi).elim _ _
  let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hs : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
  have hi : HasInjectiveDimensionLT (cokernel j) 1 :=
    (hs.hasInjectiveDimensionLT_X₃_iff 0 (show Injective I from inferInstance)).mpr hG
  exact injective_iff_hasInjectiveDimensionLT_one.mpr hi

section

variable {K : Type u} [Field K]

private abbrev CoefMod (K : Type u) [Field K] := ModuleCat.{u} K

private def lcPresheaf (X : TopCat.{u}) : X.Presheaf (CoefMod K) where
  obj U := ModuleCat.of K (LocallyConstant U.unop K)
  map i := ModuleCat.ofHom (LocallyConstant.comapₗ K
    ⟨fun x => i.unop x, (Opens.isOpenEmbedding_of_le i.unop.le).continuous⟩)
  map_id := by intros; ext f x; rfl
  map_comp := by intros; ext f x; rfl

private def lcPredicate (X : TopCat.{u}) : TopCat.LocalPredicate (fun _ : X => K) where
  pred := IsLocallyConstant
  res i _ hf := hf.comp_continuous (Opens.isOpenEmbedding_of_le i.le).continuous
  locality f h := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨V, hx, i, hi⟩ := h x
    obtain ⟨A, hA, hxA, heq⟩ := hi.exists_open ⟨x.val, hx⟩
    refine ⟨i '' A, (Opens.isOpenEmbedding_of_le i.le).isOpenMap _ hA,
      ⟨⟨x.val, hx⟩, hxA, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact heq _ hy

private def lcSheaf (X : TopCat.{u}) : X.Sheaf (CoefMod K) := by
  refine ⟨lcPresheaf X, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (CoefMod K)) _).2 ?_⟩
  let e : TopCat.subpresheafToTypes (lcPredicate (K := K) X).toPrelocalPredicate ≅
      lcPresheaf X ⋙ forget (CoefMod K) :=
    NatIso.ofComponents (fun _ => Equiv.toIso
      ⟨fun f => ⟨f.val, f.property⟩, fun f => ⟨f.toFun, f.isLocallyConstant⟩,
        fun _ => rfl, fun _ => rfl⟩) (by intros; rfl)
  exact TopCat.Presheaf.isSheaf_of_iso e (TopCat.subpresheafToTypes.isSheaf (lcPredicate (K := K) X))

private def inclusion {X : TopCat.{u}} (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private abbrev lcOn {X : TopCat.{u}} (S : Set X) : X.Sheaf (CoefMod K) :=
  (TopCat.Sheaf.pushforward (CoefMod K) (inclusion S)).obj (lcSheaf (TopCat.of S))

private def restrictLC {X : TopCat.{u}} (S : Set X) : lcSheaf X ⟶ lcOn (K := K) S where
  hom :=
    { app := fun V => ModuleCat.ofHom (LocallyConstant.comapₗ K
        ⟨fun x => ⟨x.val.val, x.property⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)
      naturality := by intros; ext f x; rfl }

private lemma restrictLC_epi {X : TopCat.{u}} (S : Set X) (hS : IsClosed S) : Epi (restrictLC (K := K) S) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (restrictLC (K := K) S)).mp
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro V t x hx
  change LocallyConstant ((Opens.map (inclusion S)).obj V) K at t
  by_cases h : x ∈ S
  · let x' : (Opens.map (inclusion S)).obj V := ⟨⟨x, h⟩, hx⟩
    obtain ⟨A, hA, hxA, ht⟩ := t.isLocallyConstant.exists_open x'
    let p : ((Opens.map (inclusion S)).obj V) → X := fun y => y.val.val
    have hp : Topology.IsInducing p := Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    obtain ⟨B, hB, hBA⟩ := hp.isOpen_iff.mp hA
    let W : Opens X := ⟨B, hB⟩ ⊓ V
    have leWV : W ≤ V := inf_le_right
    refine ⟨W, leWV, ⟨LocallyConstant.const _ (t x'), ?_⟩, ?_⟩
    · apply LocallyConstant.ext
      intro y
      change t x' = t ⟨y.val, leWV y.property⟩
      apply (ht _ _).symm
      rw [← hBA]
      exact y.property.1
    · refine ⟨?_, hx⟩
      change x' ∈ p ⁻¹' B
      rwa [hBA]
  · let W : Opens X := ⟨Sᶜ, hS.isOpen_compl⟩ ⊓ V
    refine ⟨W, inf_le_right, ⟨0, ?_⟩, ⟨h, hx⟩⟩
    apply LocallyConstant.ext
    intro y
    exact (y.property.1 y.val.property).elim

end

section

-- Free modules on the representable presheaves turn an open inclusion into
-- a monomorphism. The Yoneda lemma identifies extension across it with
-- extension of sections.
private lemma injective_extends {K : Type u} [Field K] {X : TopCat.{u}}
    (Q : X.Sheaf (ModuleCat.{u} K)) [hQ : Injective Q]
    {U V : Opens X} (i : U ⟶ V) (s : Q.obj.obj (op U)) :
    ∃ t : Q.obj.obj (op V), Q.obj.map i.op t = s := by
  let J := Opens.grothendieckTopology X
  let A := (ModuleCat.adj K).whiskerRight (Opens X)ᵒᵖ
  haveI : Injective Q.obj :=
    (sheafificationAdjunction J (ModuleCat.{u} K)).map_injective Q hQ
  let m := Functor.whiskerRight (yoneda.map i) (ModuleCat.free K)
  haveI (W : (Opens X)ᵒᵖ) : Mono (m.app W) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (Finsupp.mapDomain ((yoneda.map i).app W))
    apply Finsupp.mapDomain_injective
    intro a b _
    change W.unop ⟶ U at a b
    exact Subsingleton.elim (α := W.unop ⟶ U) a b
  haveI : Mono m := NatTrans.mono_of_mono_app m
  let g := (A.homEquiv _ Q.obj).symm (yonedaEquiv.symm s)
  let t := Injective.factorThru g m
  refine ⟨yonedaEquiv ((A.homEquiv _ Q.obj) t), ?_⟩
  change (Q.obj ⋙ forget (ModuleCat.{u} K)).map i.op _ = _
  rw [yonedaEquiv_naturality, ← A.homEquiv_naturality_left]
  change yonedaEquiv ((A.homEquiv _ Q.obj) (m ≫ Injective.factorThru g m)) = s
  rw [Injective.comp_factorThru]
  simp [g]

end

section

-- The comparison with the pullback is an isomorphism by the short five lemma.
private lemma quotientSquare {C : Type v} [Category.{w} C] [Abelian C]
    {D B I : C} (p : D ⟶ B) [Epi p]
    (j : kernel p ⟶ I) [Mono j] (t : D ⟶ I)
    (ht : kernel.ι p ≫ t = j) (s : B ⟶ cokernel j)
    (hs : t ≫ cokernel.π j = p ≫ s) :
    IsPullback t p (cokernel.π j) s := by
  let m := pullback.lift t p hs
  let k := pullback.lift j (0 : kernel p ⟶ B) (by simp : j ≫ cokernel.π j = 0 ≫ s)
  have hk0 : k ≫ pullback.snd (cokernel.π j) s = 0 := pullback.lift_snd _ _ _
  have hk1 : k ≫ pullback.fst (cokernel.π j) s = j := pullback.lift_fst _ _ _
  letI : Mono k := mono_of_mono_fac hk1
  have hklim : IsLimit (KernelFork.ofι k hk0) := by
    apply KernelFork.IsLimit.ofι' k hk0
    intro A a ha
    have haq : (a ≫ pullback.fst (cokernel.π j) s) ≫ cokernel.π j = 0 := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ha, zero_comp]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel j)) (a ≫ pullback.fst (cokernel.π j) s) haq
    refine ⟨l, ?_⟩
    apply pullback.hom_ext
    · simpa only [Category.assoc, hk1, KernelFork.ι_ofι] using hl
    · simp [ha, hk0]
  let Sj := ShortComplex.mk k (pullback.snd (cokernel.π j) s) hk0
  let Sp := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hSj : Sj.ShortExact :=
    { exact := Sj.exact_of_f_is_kernel hklim, mono_f := inferInstance, epi_g := inferInstance }
  have hSp : Sp.ShortExact :=
    { exact := ShortComplex.exact_kernel p, mono_f := inferInstance, epi_g := inferInstance }
  let f : Sp ⟶ Sj :=
    { τ₁ := 𝟙 _, τ₂ := m, τ₃ := 𝟙 _
      comm₁₂ := by
        change 𝟙 _ ≫ k = kernel.ι p ≫ m
        symm
        apply pullback.hom_ext
        · simp [m, hk1, ht, pullback.lift_fst]
        · simp [m, hk0, pullback.lift_snd]
      comm₂₃ := by simp [Sp, Sj, m, pullback.lift_snd] }
  haveI : IsIso m := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' f hSp hSj
    (by dsimp [f]; infer_instance) (by dsimp [f]; infer_instance)
  exact IsPullback.of_iso_pullback ⟨hs⟩ (asIso m) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end

section

variable {X : TopCat.{u}} (e : X ≃ₜ ℝ) {K : Type u} [Field K] [CharZero K]

private def Z : Set X := {x | (e x)⁻¹ ∈ Set.range ((↑) : ℤ → ℝ)}

private def positive : Opens X := ⟨e ⁻¹' Ioi 0, isOpen_Ioi.preimage e.continuous⟩

private lemma closedZ : IsClosed (Z e) := by
  change IsClosed (e ⁻¹' {x : ℝ | x⁻¹ ∈ Set.range ((↑) : ℤ → ℝ)})
  apply IsClosed.preimage e.continuous
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hn : x ≠ 0 := by
    rintro rfl
    exact hx (by exact ⟨0, by simp⟩)
  exact (continuousAt_inv₀ hn) (Real.isClosed_range_intCast.isOpen_compl.mem_nhds hx)

private def profile : LocallyConstant ((Opens.map (inclusion (Z e))).obj (positive e)) K := by
  let g : ((Opens.map (inclusion (Z e))).obj (positive e)) → ℤ := fun x => ⌊(e x.val.val)⁻¹⌋
  have hg : ∀ x, (g x : ℝ) = (e x.val.val)⁻¹ := by
    intro x
    obtain ⟨j, hj⟩ := x.val.property
    change (⌊(e x.val.val)⁻¹⌋ : ℝ) = _
    rw [← hj, Int.floor_intCast]
  have hc : Continuous g := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    change Continuous (fun x => (g x : ℝ))
    simp only [hg]
    exact (e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
      (fun x => ne_of_gt x.property)
  exact ⟨fun x => (g x : K), ((IsLocallyConstant.iff_continuous g).2 hc).comp _⟩

private lemma profile_apply (x : (Opens.map (inclusion (Z e))).obj (positive e)) :
    profile e x = (⌊(e x.val.val)⁻¹⌋ : K) := rfl

private lemma noLocalLift (W : Opens X) (hW : e.symm 0 ∈ W)
    (f : LocallyConstant (W ⊓ positive e : Opens X) K) :
    ¬ ∀ (x : (Opens.map (inclusion (Z e))).obj (W ⊓ (positive e))),
      f ⟨x.val.val, x.property⟩ = profile e ⟨x.val, x.property.2⟩ := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (W.isOpen.preimage e.symm.continuous) 0 hW
  have hsub : ∀ x ∈ Ioo (0 : ℝ) ε, e.symm x ∈ (W ⊓ positive e : Opens X) := by
    intro x hx
    refine ⟨hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2), ?_⟩
    change 0 < e (e.symm x)
    simpa using hx.1
  let g : Ioo (0 : ℝ) ε → (W ⊓ positive e : Opens X) :=
    fun x => ⟨e.symm x.val, hsub _ x.property⟩
  have hg : Continuous g := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hconn : PreconnectedSpace (Ioo (0 : ℝ) ε) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹ : ℝ)
  have hx1 : (m : ℝ)⁻¹ ∈ Ioo (0 : ℝ) ε := by
    have hp : 0 < (m : ℝ) := (inv_pos.mpr hε).trans hm
    exact ⟨inv_pos.mpr hp, (inv_lt_comm₀ hp hε).mpr hm⟩
  have hx2 : ((m + 1 : ℕ) : ℝ)⁻¹ ∈ Ioo (0 : ℝ) ε := by
    have hm' : ε⁻¹ < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hp : 0 < ((m + 1 : ℕ) : ℝ) := (inv_pos.mpr hε).trans hm'
    exact ⟨inv_pos.mpr hp, (inv_lt_comm₀ hp hε).mpr hm'⟩
  have hz (a : ℕ) : e.symm ((a : ℝ)⁻¹) ∈ Z e := by
    refine ⟨(a : ℤ), ?_⟩
    change _ = (e (e.symm ((a : ℝ)⁻¹)))⁻¹
    simp
  have hp (a : ℕ) (ha : (a : ℝ)⁻¹ ∈ Ioo (0 : ℝ) ε) :
      f (g ⟨(a : ℝ)⁻¹, ha⟩) = (a : K) := by
    rw [h ⟨⟨_, hz a⟩, hsub _ ha⟩, profile_apply]
    simp
  have heq := (f.comap ⟨g, hg⟩).apply_eq_of_preconnectedSpace
    ⟨_, hx1⟩ ⟨_, hx2⟩
  change f (g ⟨_, hx1⟩) = f (g ⟨_, hx2⟩) at heq
  rw [hp m hx1, hp (m + 1) hx2] at heq
  exact (Nat.ne_of_lt (Nat.lt_succ_self m)) (Nat.cast_injective heq)

end

section

variable {X : TopCat.{u}} {K : Type u} [Field K] [CharZero K]

-- A section on the positive ray gives a section of the quotient. If it extends
-- globally, it lifts near zero and the pullback gives a forbidden local lift
-- of the original section.
private lemma obstruction (e : X ≃ₜ ℝ) :
    ∃ (F I : X.Sheaf (ModuleCat.{u} K)) (_ : Injective I) (j : F ⟶ I) (_ : Mono j),
      ¬ Injective (cokernel j) := by
  let p := restrictLC (K := K) (Z e)
  letI : Epi p := restrictLC_epi _ (closedZ e)
  let F := kernel p
  let I := Injective.under F
  let j : F ⟶ I := Injective.ι F
  letI : Mono j := by dsimp [j]; infer_instance
  refine ⟨F, I, inferInstance, j, inferInstance, ?_⟩
  intro hQ
  let Q := cokernel j
  letI : Injective Q := hQ
  let q : I ⟶ Q := cokernel.π j
  let t := Injective.factorThru j (kernel.ι p)
  have ht : kernel.ι p ≫ t = j := Injective.comp_factorThru _ _
  have htq : kernel.ι p ≫ t ≫ q = 0 := by
    rw [← Category.assoc, ht]
    exact cokernel.condition j
  let s := Abelian.epiDesc p (t ≫ q) htq
  have hs : t ≫ q = p ≫ s := (Abelian.comp_epiDesc _ _ _).symm
  have hpb : IsPullback t p q s := quotientSquare p j t ht s hs
  let U := positive e
  let b : (lcOn (K := K) (Z e)).obj.obj (op U) := profile e
  obtain ⟨a, ha⟩ := injective_extends Q (homOfLE (le_top : U ≤ ⊤)) (s.hom.app _ b)
  have hq : TopCat.Presheaf.IsLocallySurjective q.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi q).mpr (by dsimp [q]; infer_instance)
  obtain ⟨W, hW, ⟨y, hy⟩, h0⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp hq
    ⊤ a (e.symm 0) (by trivial)
  let V := W ⊓ U
  let iW : V ⟶ W := homOfLE inf_le_left
  let iU : V ⟶ U := homOfLE inf_le_right
  let yV := I.obj.map iW.op y
  let bV := (lcOn (K := K) (Z e)).obj.map iU.op b
  have hpair : q.hom.app (op V) yV = s.hom.app (op V) bV := by
    dsimp only [yV, bV]
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, ← ha]
    change Q.obj.map iW.op (Q.obj.map (homOfLE hW).op a) =
      Q.obj.map iU.op (Q.obj.map (homOfLE (le_top : U ≤ ⊤)).op a)
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp,
      ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  let ev := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K) ⋙
    (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op V) ⋙ forget (ModuleCat.{u} K)
  have hev := hpb.map ev
  obtain ⟨f, -, hf⟩ := Types.exists_of_isPullback hev yV bV hpair
  apply noLocalLift e W h0 f
  intro x
  exact congrArg (fun g : LocallyConstant _ K => g x) hf

end

private abbrev RealSheaves := TopCat.Sheaf (ModuleCat.{u} (ULift.{u} ℚ)) (TopCat.of (ULift.{u} ℝ))

private lemma dimension_one_impossible : ¬ OMA.S_mo_168082.HasCohomologicalDimension RealSheaves.{u} 1 := by
  intro hd
  letI : CharZero (ULift.{u} ℚ) := ⟨fun a b hab => by
    apply Nat.cast_injective (R := ℚ)
    exact congrArg ULift.down hab⟩
  obtain ⟨F, I, hI, j, hj, hn⟩ := obstruction (K := ULift.{u} ℚ) (X := TopCat.of (ULift.{u} ℝ)) Homeomorph.ulift
  exact hn (quotientInjective hd.1 j)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168082.main) := by
  intro h
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ℝ :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.chartedSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (ULift ℝ) :=
    (Homeomorph.ulift (X := ℝ)).symm.chartedSpace
  exact dimension_one_impossible (h 1 (ULift ℚ) (ULift ℝ))
