import OMAReductions.R_mo_224509_R1
import Mathlib

-- Credit: @bigdegenenergy

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private theorem image_dominance {X W : Scheme} (f : X ⟶ W) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  classical
  constructor
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : W.affineOpens => ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_
  · exact W.isBasis_affineOpens.isOpenCover.comap f.imageι.base.hom
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

private abbrev ProperOver (S : Scheme.{0}) := MorphismProperty.Over @IsProper ⊤ S

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_224509_R1.H1 := by
  classical
  intro G _ _ X sX _ _ _ _ ρ hρ P sP _ i _ hi
  let S : Scheme := Spec (.of ℂ)
  have : MorphismProperty.HasOfPostcompProperty @IsProper @IsProper :=
    MorphismProperty.HasOfPostcompProperty.of_le _ @IsSeparated (fun _ _ _ h => h.toIsSeparated)
  let F := MorphismProperty.Over.forget (@IsProper : MorphismProperty Scheme) ⊤ S
  let : Category (ProperOver S) :=
    MorphismProperty.Comma.instCategory (𝟭 Scheme) (Functor.fromPUnit.{0} S)
      @IsProper ⊤ ⊤
  have : HasFiniteLimits (ProperOver S) := MorphismProperty.Over.hasFiniteLimits @IsProper S
  let p : G → ProperOver S := fun _ => MorphismProperty.Over.mk ⊤ sP inferInstance
  let Q : ProperOver S := ∏ᶜ p
  let B := F.obj Q
  let C : Over S := Over.mk sX
  let D : Over S := Over.mk sP
  have : PreservesFiniteLimits F :=
    MorphismProperty.Over.instPreservesFiniteLimitsTopOverForget @IsProper S
  let π : G → (B ⟶ D) := fun g => F.map (Pi.π p g)
  have hB : IsLimit (Fan.mk B π : Fan fun _ : G => D) :=
    isLimitFanMkObjOfIsLimit F p (Pi.π p) (limit.isLimit (Discrete.functor p))
  have hpB : IsProper B.hom := Q.prop
  let r : G → (C ⟶ C) := fun g => Over.homMk (ρ g).hom (hρ g)
  have rOne : r 1 = 𝟙 C := by
    apply Over.OverMorphism.ext
    change (ρ 1).hom = 𝟙 X
    rw [map_one]
    rfl
  have rMul (g h : G) : r (g * h) = r h ≫ r g := by
    apply Over.OverMorphism.ext
    change (ρ (g * h)).hom = (ρ h).hom ≫ (ρ g).hom
    rw [map_mul]
    rfl
  let u : C ⟶ D := Over.homMk i hi
  let b : C ⟶ B := hB.lift (Fan.mk C (fun g => r g ≫ u))
  have bπ (g : G) : b ≫ π g = r g ≫ u := hB.fac _ (Discrete.mk g)
  let a (g : G) : B ⟶ B := hB.lift (Fan.mk B (fun h => π (h * g)))
  have aπ (g h : G) : a g ≫ π h = π (h * g) := hB.fac _ (Discrete.mk h)
  have aOne : a 1 = 𝟙 B := by
    apply Fan.IsLimit.hom_ext hB
    intro h
    change a 1 ≫ π h = 𝟙 B ≫ π h
    simp [aπ]
  have aMul (g h : G) : a (g * h) = a h ≫ a g := by
    apply Fan.IsLimit.hom_ext hB
    intro k
    change a (g * h) ≫ π k = (a h ≫ a g) ≫ π k
    simp [aπ, Category.assoc, mul_assoc]
  have hab (g : G) : r g ≫ b = b ≫ a g := by
    apply Fan.IsLimit.hom_ext hB
    intro h
    change (r g ≫ b) ≫ π h = (b ≫ a g) ≫ π h
    simp only [Category.assoc, bπ, aπ, rMul]
  let f : X ⟶ B.left := b.left
  have hfπ : f ≫ (π 1).left = i := by
    have e : b ≫ π 1 = u := by rw [bπ, rOne, Category.id_comp]
    exact congrArg (fun k : C ⟶ D => k.left) e
  haveI : IsImmersion (f ≫ (π 1).left) := hfπ.symm ▸ inferInstanceAs (IsImmersion i)
  haveI : IsImmersion f := IsImmersion.of_comp f (π 1).left
  have hfS : f ≫ B.hom = sX := Over.w b
  haveI : QuasiCompact (f ≫ B.hom) := hfS.symm ▸ inferInstanceAs (QuasiCompact sX)
  haveI : QuasiCompact f := QuasiCompact.of_comp f B.hom
  let j := f.toImage
  let k := f.imageι
  let sY := k ≫ B.hom
  have hjk : j ≫ k = f := f.toImage_imageι
  have hker : k.ker = f.ker := f.ker.ker_subschemeι
  haveI : IsSchemeTheoreticallyDominant j := image_dominance f
  haveI : IsReduced f.image := IsSchemeTheoreticallyDominant.isReduced j
  haveI : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set f.image)
    rw [← j.denseRange.closure_eq]
    apply IsIrreducible.closure
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image _ j.continuous.continuousOn
  have ha (g : G) : (ρ g).hom ≫ f = f ≫ (a g).left :=
    congrArg (fun e : C ⟶ B => e.left) (hab g)
  have hka (g : G) : (k ≫ (a g).left).ker = k.ker := by
    calc
      (k ≫ (a g).left).ker = (j ≫ k ≫ (a g).left).ker := by
        rw [Scheme.Hom.ker_comp j, j.ker_eq_bot, Scheme.IdealSheafData.map_bot]
      _ = ((ρ g).hom ≫ f).ker := by rw [← Category.assoc, hjk, ha]
      _ = k.ker := by
        let e : X ≅ X := ρ g
        change (e.hom ≫ f).ker = k.ker
        rw [Scheme.Hom.ker_comp_of_isIso, hker]
  let l (g : G) : f.image ⟶ f.image :=
    IsClosedImmersion.lift k (k ≫ (a g).left) (hka g).ge
  have hl (g : G) : l g ≫ k = k ≫ (a g).left := IsClosedImmersion.lift_fac _ _ _
  have lOne : l 1 = 𝟙 f.image := by
    rw [← cancel_mono k, hl, aOne]
    change k ≫ 𝟙 B.left = 𝟙 f.image ≫ k
    simp
  have lMul (g h : G) : l (g * h) = l h ≫ l g := by
    rw [← cancel_mono k, hl, Category.assoc, hl, ← Category.assoc, hl, Category.assoc, aMul]
    rfl
  let ρY : G →* Aut f.image :=
    { toFun := fun g =>
        { hom := l g
          inv := l g⁻¹
          hom_inv_id := by rw [← lMul, inv_mul_cancel, lOne]
          inv_hom_id := by rw [← lMul, mul_inv_cancel, lOne] }
      map_one' := Iso.ext lOne
      map_mul' := fun g h => Iso.ext (lMul g h) }
  refine ⟨f.image, sY, ρY, j, isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance,
    ?_, inferInstance, j.denseRange, ?_, ?_⟩
  · intro g
    change l g ≫ k ≫ B.hom = k ≫ B.hom
    rw [← Category.assoc, hl, Category.assoc, Over.w]
  · change j ≫ k ≫ B.hom = sX
    rw [← Category.assoc, hjk, hfS]
  · intro g
    change (ρ g).hom ≫ j = j ≫ l g
    rw [← cancel_mono k, Category.assoc, hjk, Category.assoc, hl, ← Category.assoc, hjk, ha]
