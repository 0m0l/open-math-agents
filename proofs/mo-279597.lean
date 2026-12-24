import OMAStatements.S_mo_279597

open OMA.S_mo_279597
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.P_mo_279597

universe u

lemma cover_nonempty {X : Scheme.{u}} {W : X.Etale} (x : W.left)
    {S : Sieve W} (h : S ∈ X.smallEtaleTopology W) :
    ∃ (V : X.Etale) (a : V ⟶ W), S a ∧ Nonempty V.left := by
  obtain ⟨T, V, a, rfl⟩ := S.exists_eq_ofArrows
  have hu := (Scheme.ofArrows_mem_smallEtaleTopology_iff a).mp h
  have hx : x ∈ ⋃ i, Set.range (a i).left := hu.symm ▸ Set.mem_univ x
  obtain ⟨i, y, _⟩ := Set.mem_iUnion.mp hx
  exact ⟨V i, a i, Sieve.ofArrows_mk _ _ i, ⟨y⟩⟩

lemma empty_top (Z : Scheme.{u}) [IsEmpty Z] : Z.smallEtaleTopology = ⊤ := by
  rw [GrothendieckTopology.eq_top_iff]
  intro W
  have : IsEmpty W.left := Function.isEmpty (β := ↥Z) W.hom
  convert (Scheme.ofArrows_mem_smallEtaleTopology_iff
    (show ∀ i : Empty, W ⟶ W from fun i => i.elim)).2 (by ext x; exact isEmptyElim x)
  ext V f
  exact ⟨False.elim, fun ⟨_, _, _, ⟨i⟩, _⟩ => i.elim⟩

abbrev Gr := AddCommGrpCat.{u+1}
abbrev ZZ := AddCommGrpCat.of (ULift.{u+1} ℤ)
abbrev ZTwo := AddCommGrpCat.of (ULift.{u+1} (ZMod 2))

def red.{v} : ZZ.{v} ⟶ ZTwo.{v} :=
  AddCommGrpCat.ofHom
    { toFun := fun z => ⟨(z.down : ZMod 2)⟩
      map_zero' := by rfl
      map_add' := by intro a b; exact ULift.ext _ _ (Int.cast_add _ _) }

lemma image_section {X U : Scheme.{u}} (j : U ⟶ X) [IsIso j] (x : X) :
    ∃ a : constantEtaleSheaf X ZZ.{u} ⟶ (etaleDirectImage j).obj (constantEtaleSheaf U ZTwo.{u}),
      a ≠ 0 := by
  let J := X.smallEtaleTopology
  let P := (Functor.const X.Etaleᵒᵖ).obj ZZ.{u}
  let B := (etaleBaseChange j).op ⋙ (constantEtaleSheaf U ZTwo.{u}).obj
  let t : P ⟶ B :=
    (Functor.const X.Etaleᵒᵖ).map red ≫
      Functor.whiskerLeft (etaleBaseChange j).op
        (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj ZTwo.{u}))
  refine ⟨(presheafToSheaf J Gr.{u}).map t, fun h => ?_⟩
  have ht : t ≫ toSheafify J B = 0 :=
    ((sheafificationAdjunction J Gr.{u}).unit.naturality t).trans (by
      dsimp; rw [h]; exact comp_zero)
  obtain ⟨V, v, hv, ⟨y⟩⟩ := cover_nonempty (W := Scheme.Etale.mk (𝟙 X)) x
    (Presheaf.equalizerSieve_mem J (toSheafify J B) (t.app _ ⟨1⟩) (t.app _ ⟨0⟩)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app ht _) ⟨1⟩).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app ht _) ⟨0⟩).symm))
  change B.map v.op (t.app _ ⟨1⟩) = B.map v.op (t.app _ ⟨0⟩) at hv
  rw [← NatTrans.naturality_apply t v.op, ← NatTrans.naturality_apply t v.op] at hv
  have y' : ((etaleBaseChange j).obj V).left := inv (pullback.fst V.hom j) y
  obtain ⟨W, a, ha, _⟩ := cover_nonempty y'
    (Presheaf.equalizerSieve_mem U.smallEtaleTopology
      (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj ZTwo.{u}))
      (X := Opposite.op _) (⟨1⟩ : ULift (ZMod 2)) ⟨0⟩ hv)
  exact one_ne_zero (congrArg ULift.down ha)

lemma fails {X U Z : Scheme.{u}} (j : U ⟶ X) (s : Z ⟶ X)
    [IsIso j] [IsEmpty Z] (x : X) : ¬ nearbyCycleRestrictionBijective j s 0 2 := by
  intro h
  obtain ⟨I, h⟩ := h
  letI := HasDerivedCategory.standard (EtaleSheaves Z)
  let c := ComplexShape.up ℤ
  let Q := HomotopyCategory.quotient (EtaleSheaves X) c
  let D := etaleDirectImage j
  let K := (D.mapHomologicalComplex c).obj I.cochainComplex
  let E := constantEtaleSheaf X ZZ.{u}
  let F := constantEtaleSheaf U ZTwo.{u}
  let d : (HomologicalComplex.single _ c 0).obj F ⟶ I.cochainComplex := I.ι'
  let b := (HomologicalComplex.singleObjXSelf c 0 F).inv ≫ d.f 0
  have : Mono b := by
    dsimp only [b, d]
    rw [I.ι'_f_zero, Iso.inv_hom_id_assoc]
    exact mono_comp' (mono_of_isLimit_fork I.isLimitKernelFork) inferInstance
  obtain ⟨a₀, ha₀⟩ := image_section j x
  let a := a₀ ≫ D.map b
  have : Mono (D.map b) := by
    have : Mono b.hom := (sheafToPresheaf _ _).map_mono b
    have : Mono (Functor.whiskerLeft (etaleBaseChange j).op b.hom) :=
      (NatTrans.mono_iff_mono_app _).mpr fun _ => inferInstanceAs (Mono (b.hom.app _))
    exact (presheafToSheaf X.smallEtaleTopology Gr.{u}).map_mono _
  have ha : a ≠ 0 := fun hz => ha₀ (zero_of_comp_mono _ hz)
  let k : (HomologicalComplex.single _ c 0).obj E ⟶ K :=
    HomologicalComplex.mkHomFromSingle a (by
      intro l hl
      change (a₀ ≫ D.map b) ≫ D.map (I.cochainComplex.d 0 l) = 0
      rw [Category.assoc, ← D.map_comp]
      have hb : b ≫ I.cochainComplex.d 0 l = 0 := by
        dsimp only [b]
        rw [Category.assoc, d.comm, HomologicalComplex.single_obj_d, zero_comp, comp_zero]
      rw [hb, D.map_zero, comp_zero])
  let sh := (shiftFunctorZero (HomotopyCategory (EtaleSheaves X) c) ℤ).inv.app (Q.obj K)
  have hg := h.injective (a₁ := Q.map k ≫ sh) (a₂ := 0) (by
    have thin {A B : HomotopyCategory (EtaleSheaves Z) c} (f g : A ⟶ B) : f = g := by
      rw [← HomotopyCategory.quotient_map_out f, ← HomotopyCategory.quotient_map_out g]
      congr 1
      ext i : 1
      exact (Sheaf.isTerminalOfEqTop (empty_top Z) _).hom_ext _ _
    rw [Functor.comp_map, Functor.comp_map]
    exact DerivedCategory.Qh.congr_map (thin _ _))
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff k).mp
    ((cancel_mono sh).mp (hg.trans zero_comp.symm))
  have hd : K.d (-1) 0 = 0 :=
    (D.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 (-1))).eq_of_src _ _
  have h0 := H.comm 0
  rw [dNext_eq H.hom (show c.Rel 0 1 by decide),
    prevD_eq H.hom (show c.Rel (-1) 0 by decide)] at h0
  simp [k, hd] at h0
  exact ha h0

lemma away_field {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] {q : A} (hq : Irreducible q) : IsLocalization.Away q K := by
  have h0 : (q : K) ≠ 0 := fun h => hq.ne_zero (Subtype.ext h)
  refine IsLocalization.Away.mk q (isUnit_iff_ne_zero.mpr h0) (fun z => ?_)
    (fun a b h => ⟨0, by rw [IsFractionRing.injective A K h]⟩)
  rcases A.mem_or_inv_mem z with hz | hz
  · exact ⟨0, ⟨z, hz⟩, by rw [pow_zero, mul_one]; rfl⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, 0, by simp⟩
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (show (⟨z⁻¹, hz⟩ : A) ≠ 0 from fun h => inv_ne_zero hz0 (congrArg Subtype.val h)) hq
  refine ⟨n, ↑u⁻¹, ?_⟩
  have : q ^ n = ↑u⁻¹ * ⟨z⁻¹, hz⟩ := by rw [hu, Units.inv_mul_cancel_left]
  rw [← map_pow, this, map_mul, mul_left_comm]
  change _ * (z * z⁻¹) = _
  rw [mul_inv_cancel₀ hz0, mul_one]

lemma counterexample {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    let f := Spec.map (CommRingCat.ofHom A.subtype)
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    Smooth f ∧ ¬ nearbyCycleRestrictionBijective (pullback.fst f f) (pullback.fst f r) 0 2 := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom A.subtype)
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  obtain ⟨q, hq⟩ := IsDiscreteValuationRing.exists_irreducible A
  have := away_field A hq
  have : IsOpenImmersion f := IsOpenImmersion.of_isLocalization q
  refine ⟨inferInstance, ?_⟩
  have : IsEmpty ↥(pullback f r) := Scheme.isEmpty_pullback f r (by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hy' : q ∈ (r y).asIdeal := by
      change IsLocalRing.residue A q ∈ y.asIdeal
      rw [(IsLocalRing.residue_eq_zero_iff q).mpr hq.not_isUnit]
      exact Ideal.zero_mem _
    rw [hy] at hy'
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy' (isUnit_iff_ne_zero.mpr
      (fun hz => hq.ne_zero (Subtype.ext hz)))))
  exact fails (pullback.fst f f) (pullback.fst f r) (show PrimeSpectrum K from ⊥)

end OMA.P_mo_279597

open OMA.P_mo_279597

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279597.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := ULift ℚ_[2]
  letI : NormedField K :=
    { toField := ULift.field
      toMetricSpace := inferInstanceAs (MetricSpace (ULift ℚ_[2]))
      norm := fun x => ‖x.down‖
      dist_eq := fun x y => dist_eq_norm_neg_add x.down y.down
      norm_mul := fun x y => norm_mul x.down y.down }
  have : IsUltrametricDist K := ⟨fun x y z =>
    IsUltrametricDist.dist_triangle_max x.down y.down z.down⟩
  have : CompleteSpace K := inferInstanceAs (CompleteSpace (ULift ℚ_[2]))
  let A : ValuationSubring K :=
    ValuationSubring.ofSubring ((PadicInt.subring 2).comap ULift.ringEquiv.toRingHom) (by
      intro x
      change ‖x.down‖ ≤ 1 ∨ ‖(x.down)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x.down‖ 1).imp id inv_le_one_of_one_le₀)
  let e : ℤ_[2] ≃+* A :=
    { toFun := fun x => ⟨⟨x.val⟩, x.prop⟩
      invFun := fun x => ⟨x.val.down, x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : IsDiscreteValuationRing A := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  obtain ⟨hs, hf⟩ := counterexample A
  exact hf (h 2 K ULift.ringEquiv.symm.toRingHom (fun _ _ => rfl) A
    (fun _ => Iff.rfl) _ _ 0 2 (by decide))
