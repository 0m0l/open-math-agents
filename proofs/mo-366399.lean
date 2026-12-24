import OMAStatements.S_mo_366399
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace OMA.PureDescent
open OMA.S_mo_366399

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y E : Type u} [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] [AddCommGroup E] [Module A E]

private def unitMap (X : Type u) [AddCommGroup X] [Module A X] :
    X →ₗ[A] B ⊗[A] X := TensorProduct.mk A B X 1

private theorem embedInjective (X : Type u) [AddCommGroup X] [Module A X] :
    ∃ (E : ModuleCat.{u} A), Module.Injective A E ∧
      ∃ j : X →ₗ[A] E, Function.Injective j := by
  letI := ModuleCat.enoughInjectives (R := A)
  obtain ⟨E, hE, j, hj⟩ := EnoughInjectives.presentation (ModuleCat.of A X)
  exact ⟨E, (Module.injective_iff_injective_object A E).mpr hE, j.hom,
    (ModuleCat.mono_iff_injective j).mp hj⟩

private theorem factorThrough [Module.Injective A E] (d : X →ₗ[A] Y) (l : X →ₗ[A] E)
    (h : d.ker ≤ l.ker) : ∃ q : Y →ₗ[A] E, q.comp d = l := by
  let e := d.rangeRestrict.quotKerEquivOfSurjective (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have h' : d.rangeRestrict.ker ≤ l.ker := by rwa [LinearMap.ker_rangeRestrict]
  let l' : d.range →ₗ[A] E :=
    (d.rangeRestrict.ker.liftQ l h').comp e.symm.toLinearMap
  obtain ⟨q, hq⟩ := Module.Injective.out d.range.subtype Subtype.val_injective l'
  refine ⟨q, LinearMap.ext fun x => ?_⟩
  have he : e.symm (d.rangeRestrict x) = d.rangeRestrict.ker.mkQ x :=
    e.symm_apply_eq.mpr rfl
  change q (d.range.subtype (d.rangeRestrict x)) = l x
  rw [hq]
  change d.rangeRestrict.ker.liftQ l h' (e.symm (d.rangeRestrict x)) = l x
  rw [he]
  rfl

private def dualOp (U V : Type u) [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] (r : B ⊗[A] E →ₗ[A] E)
    (p : B ⊗[A] V →ₗ[A] B ⊗[A] U) :
    (U →ₗ[A] E) →ₗ[A] (V →ₗ[A] E) where
  toFun l := r.comp ((l.lTensor B).comp (p.comp (unitMap V)))
  map_add' l m := by
    ext x
    simp [LinearMap.lTensor_add]
  map_smul' a l := by
    ext x
    change r ((LinearMap.lTensorHom B (a • l)) (p (unitMap V x))) =
      a • r ((LinearMap.lTensorHom B l) (p (unitMap V x)))
    rw [map_smul]
    exact r.map_smul a _

-- The split equalizer argument uses duality with injective modules (Stacks Project, Tag 08WE).
private theorem dualSplit (hp : PureMap A B) [Module.Injective A E] (d : X →ₗ[A] Y)
    (s : B ⊗[A] Y →ₗ[A] B ⊗[A] X)
    (hs : ∀ x, d.lTensor B (s (d.lTensor B x)) = d.lTensor B x) :
    ∃ (S : (d.ker →ₗ[A] E) →ₗ[A] (X →ₗ[A] E))
      (H : (X →ₗ[A] E) →ₗ[A] (Y →ₗ[A] E)),
      (∀ l (k : d.ker), S l k = l k) ∧
      (∀ l x, S (l.comp d.ker.subtype) x + H l (d x) = l x) := by
  obtain ⟨r, hr⟩ := Module.Injective.out (unitMap (A := A) (B := B) E) (hp E) (LinearMap.id)
  let p : B ⊗[A] X →ₗ[A] B ⊗[A] X := LinearMap.id - s.comp (d.lTensor B)
  let P := dualOp X X r p
  let H := dualOp X Y r s
  let c : (X →ₗ[A] E) →ₗ[A] (d.ker →ₗ[A] E) := LinearMap.lcomp A E d.ker.subtype
  have hc : Function.Surjective c := by
    intro l
    obtain ⟨m, hm⟩ := Module.Injective.out d.ker.subtype Subtype.val_injective l
    exact ⟨m, LinearMap.ext hm⟩
  have hker : c.ker ≤ P.ker := by
    intro l hl
    have hh : d.ker ≤ l.ker := by
      intro x hx
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hl) ⟨x, hx⟩
    obtain ⟨q, hq⟩ := factorThrough d l hh
    have hz : (d.lTensor B).comp p = 0 := by
      apply LinearMap.ext
      intro z
      simpa only [LinearMap.comp_apply, p, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
        LinearMap.zero_apply, sub_eq_zero] using (hs z).symm
    apply LinearMap.mem_ker.mpr
    change r.comp ((l.lTensor B).comp (p.comp (unitMap X))) = 0
    rw [← hq, LinearMap.lTensor_comp]
    apply LinearMap.ext
    intro x
    have hh := LinearMap.congr_fun hz (unitMap X x)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hh ⊢
    rw [hh, map_zero, map_zero]
  let e := c.quotKerEquivOfSurjective hc
  let S := (c.ker.liftQ P hker).comp e.symm.toLinearMap
  have hS (l : X →ₗ[A] E) : S (c l) = P l := by
    have he : e.symm (c l) = c.ker.mkQ l := e.symm_apply_eq.mpr rfl
    change c.ker.liftQ P hker (e.symm (c l)) = P l
    rw [he]
    rfl
  refine ⟨S, H, ?_, ?_⟩
  · intro l k
    obtain ⟨m, rfl⟩ := hc l
    rw [hS]
    change r (m.lTensor B (p ((1 : B) ⊗ₜ[A] (k : X)))) = m k
    have hk : d (k : X) = 0 := k.property
    simpa [p, hk, unitMap] using hr (m k)
  · intro l x
    change S (c l) x + H l (d x) = l x
    rw [hS]
    change r (l.lTensor B (p ((1 : B) ⊗ₜ[A] x))) +
      r (l.lTensor B (s ((1 : B) ⊗ₜ[A] d x))) = l x
    simpa [p, unitMap] using hr (l x)

private theorem tensorKer (hp : PureMap A B) (d : X →ₗ[A] Y)
    (s : B ⊗[A] Y →ₗ[A] B ⊗[A] X)
    (hs : ∀ x, d.lTensor B (s (d.lTensor B x)) = d.lTensor B x) :
    Function.Injective (d.ker.subtype.lTensor B) ∧
      Function.Exact (d.ker.subtype.lTensor B) (d.lTensor B) := by
  let k := d.ker.subtype
  constructor
  · obtain ⟨E, hE, j, hj⟩ := embedInjective (A := A) (B ⊗[A] d.ker)
    letI := hE
    obtain ⟨S, _, hS, _⟩ := dualSplit (E := E) hp d s hs
    let j' := TensorProduct.uncurry (RingHom.id A) B X E (S.comp (TensorProduct.curry j))
    have he : j'.comp (k.lTensor B) = j := by
      apply TensorProduct.ext'
      intro b x
      exact hS (TensorProduct.curry j b) x
    intro x y h
    apply hj
    simpa only [← he, LinearMap.comp_apply] using congrArg j' h
  · rw [LinearMap.exact_iff]
    apply le_antisymm
    · let q := (LinearMap.range (k.lTensor B)).mkQ
      obtain ⟨E, hE, j, hj⟩ := embedInjective (A := A) (B ⊗[A] X ⧸ LinearMap.range (k.lTensor B))
      letI := hE
      obtain ⟨S, H, _, hH⟩ := dualSplit (E := E) hp d s hs
      let l := TensorProduct.curry (j.comp q)
      have hl (b : B) : (l b).comp k = 0 := by
        ext x
        change j (q (b ⊗ₜ[A] (x : X))) = 0
        rw [show q (b ⊗ₜ[A] (x : X)) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr
          ⟨b ⊗ₜ[A] x, LinearMap.lTensor_tmul B k b x⟩, map_zero]
      let m := TensorProduct.uncurry (RingHom.id A) B Y E (H.comp l)
      have he : m.comp (d.lTensor B) = j.comp q := by
        apply TensorProduct.ext'
        intro b x
        have hh := hH (l b) x
        rw [hl, map_zero, LinearMap.zero_apply, zero_add] at hh
        exact hh
      intro x hx
      have hh := LinearMap.congr_fun he x
      change m (d.lTensor B x) = j (q x) at hh
      rw [LinearMap.mem_ker.mp hx, map_zero] at hh
      exact (Submodule.Quotient.mk_eq_zero _).mp (hj (hh.symm.trans (map_zero j).symm))
    · rintro x ⟨z, rfl⟩
      change (d.lTensor B).comp (k.lTensor B) z = 0
      rw [← LinearMap.lTensor_comp, show d.comp k = 0 from LinearMap.ext fun x => x.property,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
end

section
variable {A B : Type u} [CommRing A] [CommRing B]
variable (i : A →+* B)
include i


private theorem extendFaithful (hp : @PureMap.{u} A B _ _ i.toAlgebra) :
    (ModuleCat.extendScalars i : ModuleCat.{u} A ⥤ ModuleCat.{u} B).Faithful where
  map_injective {X Y} f g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    letI : Algebra A B := i.toAlgebra
    apply hp (↑Y)
    have hh := ConcreteCategory.congr_hom h ((1 : B) ⊗ₜ[A] x)
    exact hh

private theorem effectivePure (h : @Effective.{u} A B _ _ i.toAlgebra) : @PureMap.{u} A B _ _ i.toAlgebra := by
  let ad := ModuleCat.extendRestrictScalarsAdj.{u} i
  letI : (Comonad.comparison ad).IsEquivalence := h
  letI : (ModuleCat.extendScalars i : ModuleCat.{u} A ⥤ ModuleCat.{u} B).Faithful :=
    inferInstanceAs ((Comonad.comparison ad ⋙ Comonad.forget ad.toComonad).Faithful)
  intro X _ _
  have hx := (ModuleCat.mono_iff_injective (ad.unit.app (ModuleCat.of A X))).mp
    (by infer_instance)
  intro x y hxy
  apply hx
  exact ((ModuleCat.extendRestrictScalarsAdj_unit_app_apply i (ModuleCat.of A X) x).trans hxy).trans
    (ModuleCat.extendRestrictScalarsAdj_unit_app_apply i (ModuleCat.of A X) y).symm

private theorem pureEffective (hp : @PureMap.{u} A B _ _ i.toAlgebra) : @Effective.{u} A B _ _ i.toAlgebra := by
  letI : Algebra A B := i.toAlgebra
  let F : ModuleCat.{u} A ⥤ ModuleCat.{u} B := ModuleCat.extendScalars i
  let ad := ModuleCat.extendRestrictScalarsAdj.{u} i
  haveI : F.Faithful := extendFaithful i hp
  haveI : Comonad.HasEqualizerOfIsCosplitPair F := ⟨fun _ _ => inferInstance⟩
  letI : Comonad.PreservesLimitOfIsCosplitPair F := ⟨by
    intro X Y f g hfg
    let d := f.hom - g.hom
    let K := ModuleCat.of A d.ker
    let k : K ⟶ X := ModuleCat.ofHom d.ker.subtype
    have w : k ≫ f = k ≫ g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact sub_eq_zero.mp x.property
    let t := HasSplitEqualizer.isSplitEqualizer (F.map f) (F.map g)
    let r : B ⊗[A] Y →ₗ[B] B ⊗[A] X := t.rightRetraction.hom
    let s : B ⊗[A] Y →ₗ[A] B ⊗[A] X := r.restrictScalars A
    let ff : B ⊗[A] X →ₗ[B] B ⊗[A] Y := (F.map f).hom
    let gg : B ⊗[A] X →ₗ[B] B ⊗[A] Y := (F.map g).hom
    have hf (x : B ⊗[A] X) : d.lTensor B x = ff x - gg x := by
      rw [LinearMap.lTensor_sub]
      rfl
    have hs' (x : B ⊗[A] X) : d.lTensor B (s (d.lTensor B x)) = -(d.lTensor B x) := by
      have ha := ConcreteCategory.congr_hom t.top_rightRetraction x
      have hb := ConcreteCategory.congr_hom t.bottom_rightRetraction x
      have hc := ConcreteCategory.congr_hom t.condition (t.leftRetraction x)
      let y : B ⊗[A] X := (t.leftRetraction ≫ HasSplitEqualizer.equalizerι (F.map f) (F.map g)) x
      change s (ff x) = y at ha
      change s (gg x) = x at hb
      change ff y = gg y at hc
      rw [hf (s _), hf x, map_sub, ha, hb, map_sub, map_sub, hc]
      abel
    have hs (x : B ⊗[A] X) : d.lTensor B ((-s) (d.lTensor B x)) = d.lTensor B x := by
      simp only [LinearMap.neg_apply, map_neg, hs', neg_neg]
    obtain ⟨hi, he⟩ := tensorKer hp d (-s) hs
    have build {R : Type u} [CommRing R] {U V W : ModuleCat.{u} R}
        (a b : U ⟶ V) (l : W ⟶ U) (wl : l ≫ a = l ≫ b)
        (hl : Function.Injective l)
        (hex : ∀ x : U, a x = b x → ∃ z : W, l z = x) :
        IsLimit (Fork.ofι l wl) := by
      classical
      refine Fork.IsLimit.mk' _ fun c => ?_
      have hx (x : c.pt) : ∃ z : W, l z = c.ι x :=
        hex _ (ConcreteCategory.congr_hom c.condition x)
      let m : c.pt →ₗ[R] W :=
        { toFun := fun x => (hx x).choose
          map_add' := fun x y => hl (by
            calc
              l (hx (x + y)).choose = c.ι (x + y) := (hx (x + y)).choose_spec
              _ = c.ι x + c.ι y := map_add c.ι.hom x y
              _ = l ((hx x).choose + (hx y).choose) := by
                exact ((map_add l.hom _ _).trans
                  (congrArg₂ (· + ·) (hx x).choose_spec (hx y).choose_spec)).symm)
          map_smul' := fun r x => hl (by
            calc
              l (hx (r • x)).choose = c.ι (r • x) := (hx (r • x)).choose_spec
              _ = r • c.ι x := c.ι.hom.map_smul r x
              _ = l (r • (hx x).choose) :=
                ((l.hom.map_smul r _).trans (congrArg (r • ·) (hx x).choose_spec)).symm) }
      refine ⟨ModuleCat.ofHom m, ?_, ?_⟩
      · apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => (hx x).choose_spec
      · intro n hn
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact hl ((ConcreteCategory.congr_hom hn x).trans (hx x).choose_spec.symm)
    apply preservesLimit_of_preserves_limit_cone
      (build f g k w Subtype.val_injective fun x hx => ⟨⟨x, sub_eq_zero.mpr hx⟩, rfl⟩)
    refine (isLimitMapConeForkEquiv F w).symm ?_
    apply build _ _ _ _ hi
    intro x hx
    exact (he x).mp ((hf x).trans (sub_eq_zero.mpr hx))⟩
  let c := Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms ad
  letI := c
  exact ComonadicLeftAdjoint.eqv (L := F)
end

private theorem regularNotPure :
    ∃ (f g : ℤ × ℤ →+* ZMod 2),
      IsRegularMono (CommRingCat.ofHom (algebraMap (f.eqLocus g) (ℤ × ℤ))) ∧
      ¬ PureMap (f.eqLocus g) (ℤ × ℤ) := by
  let f := (Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ)
  let g := (Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ)
  refine ⟨f, g, ?_, ?_⟩
  · exact ⟨⟨⟨CommRingCat.of (ZMod 2), CommRingCat.ofHom f, CommRingCat.ofHom g,
      by
        ext x
        exact x.property,
      CommRingCat.equalizerForkIsLimit (CommRingCat.ofHom f) (CommRingCat.ofHom g)⟩⟩⟩
  · intro hp
    let R := f.eqLocus g
    let a : R := 2
    let b : R := ⟨(2, 0), by
      change ((2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2)
      decide⟩
    let I : Ideal R := Ideal.span {a}
    let q := Ideal.Quotient.mk I
    have ha : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have ht : (1 : ℤ × ℤ) ⊗ₜ[R] q b = 0 := by
      change (1 : ℤ × ℤ) ⊗ₜ[R] (b • (1 : R ⧸ I)) = 0
      rw [← TensorProduct.smul_tmul, show b • (1 : ℤ × ℤ) = a • ((1, 0) : ℤ × ℤ) from by
        change ((2, 0) : ℤ × ℤ) * 1 = ((2, 2) : ℤ × ℤ) * (1, 0)
        norm_num]
      rw [TensorProduct.smul_tmul]
      change ((1, 0) : ℤ × ℤ) ⊗ₜ[R] q a = 0
      rw [ha, TensorProduct.tmul_zero]
    have hq : q b = 0 := hp (R ⧸ I) (ht.trans (TensorProduct.tmul_zero _ _).symm)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    have h₁ : 2 = 2 * c.val.1 := congrArg (fun z : R => z.val.1) hc
    have h₂ : 0 = 2 * c.val.2 := congrArg (fun z : R => z.val.2) hc
    have hc₁ : c.val.1 = 1 := by omega
    have hc₂ : c.val.2 = 0 := by omega
    have he : (c.val.1 : ZMod 2) = (c.val.2 : ZMod 2) := c.property
    rw [hc₁, hc₂] at he
    exact (by decide : ((1 : ℤ) : ZMod 2) ≠ ((0 : ℤ) : ZMod 2)) he

private theorem productPure : PureMap ℤ (ℤ × ZMod 2) := by
  intro X _ _
  let p := TensorProduct.map (LinearMap.fst ℤ ℤ (ZMod 2)) (LinearMap.id : X →ₗ[ℤ] X)
  intro x y h
  have hh := congrArg (fun z => TensorProduct.lid ℤ X (p z)) h
  simp only [p, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul] at hh
  rw [show LinearMap.fst ℤ ℤ (ZMod 2) (1 : ℤ × ZMod 2) = 1 from rfl] at hh
  have hOne (z : X) := @one_smul ℤ X _ (‹Module ℤ X›.toDistribMulAction.toMulAction) z
  exact ((hOne x).symm.trans hh).trans (hOne y)

private theorem productKillsInjection :
    ∃ f : ℤ →ₗ[ℤ] ℤ, Function.Injective f ∧
      ¬ Function.Injective (f.lTensor (ℤ × ZMod 2)) := by
  let f : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    change 2 * x = 2 * y at h
    omega
  · intro h
    let b : ℤ × ZMod 2 := (0, 1)
    have hz : (f.lTensor (ℤ × ZMod 2)) (b ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
      rw [LinearMap.lTensor_tmul]
      change b ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) = 0
      rw [← TensorProduct.smul_tmul, show (2 : ℤ) • b = 0 by decide, TensorProduct.zero_tmul]
    have hh := h (hz.trans (map_zero _).symm)
    have hb := congrArg (TensorProduct.rid ℤ (ℤ × ZMod 2)) hh
    exact (by decide : b ≠ 0) (by simpa using hb)

private theorem effectiveIffPure (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Effective A B ↔ PureMap A B := by
  let P (a : Algebra A B) := @Effective.{u} A B _ _ a ↔ @PureMap.{u} A B _ _ a
  have h : (algebraMap A B).toAlgebra = ‹Algebra A B› := toAlgebra_algebraMap
  exact Eq.mp (congrArg P h)
    ⟨effectivePure (algebraMap A B), pureEffective (algebraMap A B)⟩

end OMA.PureDescent

theorem OMA.solution : type_of% @OMA.S_mo_366399.main := by
  open OMA.PureDescent in
  refine ⟨?_, ?_, (effectiveIffPure _ _).mpr productPure, ?_, productKillsInjection⟩
  · intro A B _ _ _
    have h := effectiveIffPure A B
    refine ⟨h, fun hf => ?_⟩
    letI := hf
    refine ⟨h.mpr (fun X _ _ => Module.FaithfullyFlat.tensorProduct_mk_injective X), ?_⟩
    intro X Y Z _ _ _ _ _ _ f g
    exact Module.FaithfullyFlat.lTensor_exact_iff_exact A B f g
  · obtain ⟨f, g, hg, hp⟩ := regularNotPure
    exact ⟨f, g, hg, fun h => hp ((effectiveIffPure _ _).mp h)⟩
  · intro hf
    letI := hf
    obtain ⟨f, hi, hn⟩ := productKillsInjection
    exact hn (Module.Flat.lTensor_preserves_injective_linearMap f hi)
