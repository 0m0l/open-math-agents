import OMAReductions.R_mo_88286_R1

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_88286
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section

namespace JacobianDimensionOne

variable {k : Type} [Field k]

private lemma first_slice_range (X : Space k) [Surjective X.hom]
    (a : 𝟙_ (Space k) ⟶ X) (t : Spec (CommRingCat.of k)) :
    Set.range (lift (toUnit X ≫ a) (𝟙 X)).left =
      (fst X X).left ⁻¹' {a.left t} := by
  have h : lift (toUnit X ≫ a) (𝟙 X) = (λ_ X).inv ≫ (a ⊗ₘ 𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  have : Subsingleton ↥(𝟙_ (Space k)).left :=
    inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of k)))
  have ha : Set.range a.left = {a.left t} := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      rw [Subsingleton.elim s t]
      exact Set.mem_singleton _
    · intro hz
      exact ⟨t, (Set.mem_singleton_iff.mp hz).symm⟩
  have hs : Set.range ((λ_ X).inv : X ⟶ 𝟙_ (Space k) ⊗ X).left = Set.univ := by
    have : IsIso ((Over.forget (Spec (CommRingCat.of k))).map (λ_ X).inv) := inferInstance
    exact Set.range_eq_univ.mpr
      ((Over.forget (Spec (CommRingCat.of k))).map (λ_ X).inv).surjective
  rw [h, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hs,
    Set.image_univ, Over.tensorHom_left]
  simp [Scheme.Pullback.range_map, ha]

-- Rigidity via the image of the graph over the first factor, using the
-- finite-image argument from Mathlib.AlgebraicGeometry.Group.Abelian.
set_option maxHeartbeats 4000000 in
private lemma rigid (X Y : Space k) [IsProper X.hom] [GeometricallyIntegral X.hom]
    [Smooth X.hom] [IsProper Y.hom] (a : 𝟙_ (Space k) ⟶ X) (b : 𝟙_ (Space k) ⟶ Y)
    (f : X ⊗ X ⟶ Y) (h : lift (toUnit X ≫ a) (𝟙 X) ≫ f = toUnit X ≫ b) :
    f = fst X X ≫ lift (𝟙 X) (toUnit X ≫ a) ≫ f := by
  let t : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  let p := (fst X X).left
  let q := (fst X Y).left
  let g : X ⊗ X ⟶ X ⊗ Y := lift (fst X X) f
  let s : X ⟶ X ⊗ Y := lift (𝟙 X) (lift (𝟙 X) (toUnit X ≫ a) ≫ f)
  have hp : g.left ≫ q = p := by
    change (g ≫ fst X Y).left = _
    simp [g, p]
  have hqs : s.left ≫ q = 𝟙 X.left := by
    change (s ≫ fst X Y).left = 𝟙 X.left
    simp [s]
  have : IsProper p := by dsimp [p]; infer_instance
  have : IsProper q := by dsimp [q]; infer_instance
  have : GeometricallyIntegral p := by dsimp [p]; infer_instance
  have : IsProper (g.left ≫ q) := by rw [hp]; infer_instance
  have : IsProper g.left := IsProper.of_comp _ q
  have : IsClosedImmersion (s.left ≫ q) := by rw [hqs]; infer_instance
  have : IsClosedImmersion s.left := IsClosedImmersion.of_comp _ q
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth p := by dsimp [p]; infer_instance
  have : IsIntegral (X ⊗ X).left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  have : IsProper (X ⊗ X).hom := by dsimp; infer_instance
  have : JacobsonSpace (X ⊗ X).left := LocallyOfFiniteType.jacobsonSpace (X ⊗ X).hom
  have : Subsingleton ↥(𝟙_ (Space k)).left :=
    inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of k)))
  have hfin : (g.left '' (p ⁻¹' {a.left t})).Finite := by
    rw [← first_slice_range X a t, ← Set.range_comp, ← TopCat.coe_comp,
      ← Scheme.Hom.comp_base, ← Over.comp_left]
    have hg : lift (toUnit X ≫ a) (𝟙 X) ≫ g = toUnit X ≫ lift a b := by
      simp [g, comp_lift, h]
    rw [hg, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    refine ((Set.finite_singleton ((lift a b).left t)).subset ?_)
    rintro _ ⟨z, ⟨w, rfl⟩, rfl⟩
    rw [Subsingleton.elim ((toUnit X).left w) t]
    exact Set.mem_singleton _
  obtain ⟨U, htU, hU⟩ := exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage
    g.left q (a.left t) (hp.symm ▸ hfin)
  have hfinite (x : U) : (q ⁻¹' {x.1} ∩ Set.range g.left).Finite := by
    let m := g.left.imageι ≫ q
    have : IsFinite (m ∣_ U) := hU
    refine (((m ∣_ U).finite_preimage_singleton x).image
      ((m ⁻¹ᵁ U).ι ≫ g.left.imageι)).subset ?_
    rintro z ⟨hz, hz'⟩
    have hr : Set.range g.left.imageι = closure (Set.range g.left) := by
      change Set.range g.left.ker.subschemeι = _
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
    obtain ⟨w, hw⟩ : z ∈ Set.range g.left.imageι := hr ▸ subset_closure hz'
    have hw' : m w = x.1 := by
      change q z = x.1 at hz
      simpa [m, Scheme.Hom.comp_apply, hw] using hz
    let y : m ⁻¹ᵁ U := ⟨w, by change m w ∈ U; rw [hw']; exact x.2⟩
    refine ⟨y, ?_, ?_⟩
    · change (m ∣_ U) y = x
      apply Subtype.ext
      change U.ι ((m ∣_ U) y) = x.1
      calc
        _ = ((m ∣_ U) ≫ U.ι) y := (Scheme.Hom.comp_apply _ _ _).symm
        _ = ((m ⁻¹ᵁ U).ι ≫ m) y :=
          congrArg (fun (e : (m ⁻¹ᵁ U).toScheme ⟶ X.left) ↦ e y) (morphismRestrict_ι m U)
        _ = m w := Scheme.Hom.comp_apply _ _ _
        _ = _ := hw'
    · exact (Scheme.Hom.comp_apply _ _ _).trans hw
  let V : (X ⊗ X).left.Opens := p ⁻¹ᵁ U
  have hV : Dense (V : Set (X ⊗ X).left) :=
    V.isOpen.dense (.preimage ⟨_, htU⟩ p.surjective)
  have hrange : Set.range g.left ⊆ Set.range s.left := by
    have hclosed : IsClosed (g.left ⁻¹' Set.range s.left) :=
      s.left.isClosedEmbedding.isClosed_range.preimage g.left.continuous
    have hsubset : (V : Set (X ⊗ X).left) ∩ closedPoints (X ⊗ X).left ⊆
        g.left ⁻¹' Set.range s.left := by
      rintro y ⟨hy, hyc⟩
      let x := p y
      have hx : IsClosed {x} := by
        simpa [x] using p.isClosedMap _ (mem_closedPoints_iff.mp hyc)
      have hgeom : IsPreirreducible (p ⁻¹' {x}) := by
        rw [← p.range_fiberι]
        rw [← Set.image_univ]
        exact (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.image _
          (p.fiberι x).continuous.continuousOn
      have hsmall : (g.left '' closure (p ⁻¹' {x})).Subsingleton :=
        subsingleton_image_closure_of_finite_of_isPreirreducible
          (hx.preimage p.continuous).isLocallyClosed hgeom g.left.continuous g.left.isClosedMap
          ((hfinite ⟨x, hy⟩).subset (by
            rintro _ ⟨z, hz, rfl⟩
            refine ⟨?_, ⟨z, rfl⟩⟩
            change q (g.left z) = x
            rw [← Scheme.Hom.comp_apply, hp]
            exact hz))
      let y' := (lift (𝟙 X) (toUnit X ≫ a)).left x
      have hpy' : p y' = x := by
        simp only [y', ← Scheme.Hom.comp_apply, ← Over.comp_left, p, lift_fst]
        rfl
      have hg' : g.left y' = s.left x := by
        have H : lift (𝟙 X) (toUnit X ≫ a) ≫ g = s := by simp [g, s, comp_lift]
        dsimp only [y']
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, H]
      exact ⟨x, hg'.symm.trans (hsmall ⟨y, subset_closure rfl, rfl⟩
        ⟨y', subset_closure hpy', rfl⟩).symm⟩
    have hc := closure_minimal hsubset hclosed
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure V.isOpen.isLocallyClosed,
      hV.closure_eq] at hc
    exact Set.range_subset_iff.mpr (fun z ↦ hc (Set.mem_univ z))
  let i := pullback.fst g.left s.left
  let j := pullback.snd g.left s.left
  have hi : i ≫ g.left = j ≫ s.left := pullback.condition
  haveI : IsClosedImmersion i := by dsimp [i]; infer_instance
  haveI : Surjective i := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall (fun z ↦ hrange ⟨z, rfl⟩)
  haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  have hj : j = i ≫ p := by
    have H := congrArg (fun m ↦ m ≫ q) hi
    simpa only [Category.assoc, hp, hqs, Category.comp_id] using H.symm
  have hgs : g.left = p ≫ s.left := by
    rw [← cancel_epi i, ← Category.assoc, ← hj, hi]
  have H : g = fst X X ≫ s := Over.OverMorphism.ext hgs
  simpa [g, s] using congrArg (fun m ↦ m ≫ snd X Y) H

private lemma split_map {A B : CommGrp (Space k)} (hA : IsAbelianVariety A)
    (hB : IsAbelianVariety B) (f : A.X ⊗ A.X ⟶ B.X)
    (he : lift MonObj.one MonObj.one ≫ f = MonObj.one) :
    f = (fst A.X A.X ≫ lift (𝟙 A.X) 1 ≫ f) *
        (snd A.X A.X ≫ lift 1 (𝟙 A.X) ≫ f) := by
  have := hA.1
  have := hA.2.1
  have := hA.2.2
  have := hB.2.1
  let u : A.X ⟶ B.X := lift (𝟙 A.X) 1 ≫ f
  let v : A.X ⟶ B.X := lift 1 (𝟙 A.X) ≫ f
  have hu : MonObj.one ≫ u = MonObj.one := by
    simpa [u, ← Category.assoc, comp_lift, Hom.one_def] using he
  have hv : MonObj.one ≫ v = MonObj.one := by
    simpa [v, ← Category.assoc, comp_lift, Hom.one_def] using he
  have hu' : (1 : A.X ⟶ A.X) ≫ u = 1 := by simp [Hom.one_def, Category.assoc, hu]
  have hv' : (1 : A.X ⟶ A.X) ≫ v = 1 := by simp [Hom.one_def, Category.assoc, hv]
  let g : A.X ⊗ A.X ⟶ B.X := f / ((fst A.X A.X ≫ u) * (snd A.X A.X ≫ v))
  have hg₁ : lift 1 (𝟙 A.X) ≫ g = 1 := by
    simp [g, GrpObj.comp_div, MonObj.comp_mul, ← Category.assoc, hu', v]
  have hg₂ : lift (𝟙 A.X) 1 ≫ g = 1 := by
    simp [g, GrpObj.comp_div, MonObj.comp_mul, ← Category.assoc, hv', u]
  have hg : g = 1 := by
    rw [rigid A.X B.X MonObj.one MonObj.one g hg₁]
    change fst A.X A.X ≫ (lift (𝟙 A.X) 1 ≫ g) = 1
    rw [hg₂, MonObj.comp_one]
  exact div_eq_one.mp hg

set_option maxHeartbeats 2000000 in
theorem step : OMA.R_mo_88286_R1.H1 := by
  intro F _ A hA hdim
  let d : A.X ⊗ A.X ⟶ A.X := fst A.X A.X / snd A.X A.X
  have hd : lift (𝟙 A.X) (1 : A.X ⟶ A.X) ≫ d = 𝟙 A.X := by
    simp [d, GrpObj.comp_div]
  refine ⟨hA, A.X, hA.1, hA.2.1, hA.2.2, hdim, d, ?_, ?_⟩
  · change lift (𝟙 A.X) (𝟙 A.X) ≫ d = (1 : A.X ⟶ A.X)
    simp [d, GrpObj.comp_div]
  · intro B hB f hf
    let u : A.X ⟶ B.X := lift (𝟙 A.X) 1 ≫ f
    let v : A.X ⟶ B.X := lift 1 (𝟙 A.X) ≫ f
    have hf' : lift (𝟙 A.X) (𝟙 A.X) ≫ f = (1 : A.X ⟶ B.X) := hf
    have he : lift MonObj.one MonObj.one ≫ f = MonObj.one := by
      simpa [comp_lift, Hom.one_def, ← Category.assoc] using
        congrArg (fun m ↦ MonObj.one (X := A.X) ≫ m) hf'
    have hu : MonObj.one ≫ u = MonObj.one := by
      simpa [u, ← Category.assoc, comp_lift, Hom.one_def] using he
    have hs : f = (fst A.X A.X ≫ u) * (snd A.X A.X ≫ v) := split_map hA hB f he
    have hv : v = u⁻¹ := by
      have H : u * v = 1 := by
        simpa [MonObj.comp_mul, ← Category.assoc] using
          (congrArg (fun m ↦ lift (𝟙 A.X) (𝟙 A.X) ≫ m) hs).symm.trans hf'
      exact eq_inv_of_mul_eq_one_right H
    have hm : IsMonHom u := by
      constructor
      · exact hu
      · let g : A.X ⊗ A.X ⟶ B.X := MonObj.mul ≫ u
        have hmul : lift MonObj.one MonObj.one ≫ MonObj.mul (X := A.X) = MonObj.one := by
          change (1 : 𝟙_ (Space F) ⟶ A.X) * 1 = 1
          exact mul_one _
        have hg : lift MonObj.one MonObj.one ≫ g = MonObj.one := by
          dsimp only [g]
          rw [← Category.assoc, hmul, hu]
        have hl : lift (𝟙 A.X) 1 ≫ MonObj.mul = 𝟙 A.X := mul_one (𝟙 A.X)
        have hr : lift 1 (𝟙 A.X) ≫ MonObj.mul = 𝟙 A.X := one_mul (𝟙 A.X)
        have H : g = (fst A.X A.X ≫ u) * (snd A.X A.X ≫ u) := by
          simpa only [g, ← Category.assoc, hl, hr, Category.id_comp] using
            split_map hA hB g hg
        change g = (u ⊗ₘ u) ≫ MonObj.mul
        rw [H, Hom.mul_def, ← lift_map, lift_fst_snd, Category.id_comp]
    refine ⟨u, ⟨hm, ?_⟩, ?_⟩
    · rw [show d ≫ u = (fst A.X A.X ≫ u) / (snd A.X A.X ≫ u) from
        GrpObj.div_comp _ _ _]
      rw [hs, hv, GrpObj.comp_inv, div_eq_mul_inv]
    · intro w hw
      simpa [← Category.assoc, hd, u] using
        congrArg (fun m ↦ lift (𝟙 A.X) (1 : A.X ⟶ A.X) ≫ m) hw.2

end JacobianDimensionOne

theorem OMA.solution : OMA.R_mo_88286_R1.H1 := JacobianDimensionOne.step
