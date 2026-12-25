import OMAStatements.S_mo_366399

/-!
The criterion is due to the work discussed in Stacks Project 08WE,
cited by the comment on MathOverflow 366399. We use Beck's theorem
and an injective-module variant of the dual splitting argument.

For a difference d of a pair split after extension, write D = B ⊗ d.
Choose t with D t D = D. For each injective I, purity gives a retraction
r of I → B ⊗ I. The operator q(g) = r (B ⊗ g) t (1 ⊗ -) satisfies
q(g) d = g whenever g vanishes on ker d. Thus g - q(g) d depends only
on the restriction of g to ker d and extends it linearly. Currying
transfers these two identities to the tensor kernel and its cokernel.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace OMA.S_mo_366399

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

variable {X Y I : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
  [AddCommGroup I] [Module A I]

private lemma factorThrough (d : X →ₗ[A] Y) (g : X →ₗ[A] I) (hg : d.ker ≤ g.ker) :
    ∃ k : d.range →ₗ[A] I, ∀ x, k (d.rangeRestrict x) = g x := by
  refine ⟨(d.ker.liftQ g hg).comp d.quotKerEquivRange.symm.toLinearMap, fun x => ?_⟩
  change d.ker.liftQ g hg (d.quotKerEquivRange.symm ⟨d x, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

private lemma injEmbed (A X : Type u) [CommRing A] [AddCommGroup X] [Module A X] :
    ∃ (I : Type u) (_ : AddCommGroup I) (_ : Module A I) (_ : Module.Injective A I)
      (e : X →ₗ[A] I), Function.Injective e := by
  let M := ModuleCat.of A X
  let J := Injective.under M
  exact ⟨J, inferInstance, inferInstance, (Module.injective_iff_injective_object A J).mpr
    (inferInstanceAs (Injective J)), (Injective.ι M).hom,
    (ModuleCat.mono_iff_injective _).mp inferInstance⟩

private lemma dualStep (hp : PureMap A B) (d : X →ₗ[A] Y)
    (t : B ⊗[A] Y →ₗ[A] B ⊗[A] X)
    (ht : ∀ z, d.lTensor B (t (d.lTensor B z)) = d.lTensor B z)
    (hi : Module.Injective A I) :
    ∃ q : (X →ₗ[A] I) →ₗ[A] (Y →ₗ[A] I),
      ∀ g : X →ₗ[A] I, d.ker ≤ g.ker → (q g).comp d = g := by
  obtain ⟨r, hr⟩ := hi.out (mk A B I 1) (hp I) LinearMap.id
  let q : (X →ₗ[A] I) →ₗ[A] (Y →ₗ[A] I) :=
    { toFun := fun g => r.comp ((g.lTensor B).comp (t.comp (mk A B Y 1)))
      map_add' := by intros; ext; simp [LinearMap.lTensor_add]
      map_smul' := by intros; ext; simp [LinearMap.lTensor_smul] }
  refine ⟨q, fun g hg => ?_⟩
  obtain ⟨k,hk⟩ := factorThrough d g hg
  obtain ⟨l,hl⟩ := hi.out d.range.subtype
    d.range.injective_subtype k
  have he : g = l.comp d := by
    ext x
    exact ((hl (d.rangeRestrict x)).trans (hk x)).symm
  rw [he]
  ext x
  change r (((l.comp d).lTensor B) (t (1 ⊗ₜ[A] d x))) = l (d x)
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply,
    ← LinearMap.lTensor_tmul B d 1 x, ht, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  exact hr _

private lemma tensorMono (hp : PureMap A B) (d : X →ₗ[A] Y)
    (t : B ⊗[A] Y →ₗ[A] B ⊗[A] X)
    (ht : ∀ z, d.lTensor B (t (d.lTensor B z)) = d.lTensor B z) :
    Function.Injective (d.ker.subtype.lTensor B) := by
  obtain ⟨I, _, _, hi, e, he⟩ := injEmbed A (B ⊗[A] d.ker)
  obtain ⟨q, hq⟩ := dualStep hp d t ht hi
  let res := d.ker.subtype.lcomp A I
  let p := LinearMap.id - (d.lcomp A I).comp q
  have hker : res.ker ≤ p.ker := by
    intro g hg
    change res g = 0 at hg
    apply sub_eq_zero.mpr
    exact (hq g (fun x hx => DFunLike.congr_fun hg (⟨x,hx⟩ : d.ker))).symm
  obtain ⟨k,hk⟩ := factorThrough res p hker
  have hs : Function.Surjective res := by
    intro g
    obtain ⟨l,hl⟩ := hi.out d.ker.subtype d.ker.injective_subtype g
    exact ⟨l, LinearMap.ext hl⟩
  let c := (curry e).codRestrict res.range (fun b => hs _)
  have hs' (b : B) : res (k (c b)) = curry e b := by
    obtain ⟨g,hg⟩ := hs (curry e b)
    have heq : c b = res.rangeRestrict g := Subtype.ext hg.symm
    rw [heq, hk, ← hg]
    ext x
    change g x - q g (d x) = g x
    rw [show d x = 0 from x.property, map_zero, sub_zero]
  have h : (lift (k.comp c)).comp (d.ker.subtype.lTensor B) = e := by
    ext b x
    exact DFunLike.congr_fun (hs' b) x
  exact Function.Injective.of_comp (f := lift (k.comp c)) (by rw [← LinearMap.coe_comp, h]; exact he)

private lemma tensorExact (hp : PureMap A B) (d : X →ₗ[A] Y)
    (t : B ⊗[A] Y →ₗ[A] B ⊗[A] X)
    (ht : ∀ z, d.lTensor B (t (d.lTensor B z)) = d.lTensor B z) :
    Function.Exact (d.ker.subtype.lTensor B) (d.lTensor B) := by
  let i := d.ker.subtype.lTensor B
  obtain ⟨I, _, _, hi, e, he⟩ := injEmbed A ((B ⊗[A] X) ⧸ i.range)
  obtain ⟨q, hq⟩ := dualStep hp d t ht hi
  let a := e.comp i.range.mkQ
  have h (b : B) : (q (curry a b)).comp d = curry a b := by
    apply hq
    intro x hx
    change e (i.range.mkQ (b ⊗ₜ[A] x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
      (show b ⊗ₜ[A] x ∈ i.range from ⟨b ⊗ₜ[A] (⟨x,hx⟩ : d.ker), rfl⟩), map_zero]
  have ha : (lift (q.comp (curry a))).comp (d.lTensor B) = a := by
    ext b x
    exact DFunLike.congr_fun (h b) x
  intro z
  constructor
  · intro hz
    apply (Submodule.Quotient.mk_eq_zero i.range).mp
    apply he
    change a z = e 0
    rw [← ha, LinearMap.comp_apply, hz, map_zero, map_zero]
  · rintro ⟨w,rfl⟩
    change (d.lTensor B ∘ₗ i) w = 0
    have hz : d.lTensor B ∘ₗ i = 0 := by
      ext b x
      change b ⊗ₜ[A] d x = 0
      rw [show d x = 0 from x.property, tmul_zero]
    rw [hz]; rfl

omit [Algebra A B] in
private lemma preserve (f : A →+* B) (hp : letI := f.toAlgebra; PureMap A B)
    {M N : ModuleCat.{u} A} (a b : M ⟶ N)
    [hs : (ModuleCat.extendScalars f).IsCosplitPair a b] :
    PreservesLimit (parallelPair a b) (ModuleCat.extendScalars f) := by
  let := f.toAlgebra
  let F := ModuleCat.extendScalars.{u,u,u} f
  obtain ⟨W,j,⟨s⟩⟩ := hs.splittable
  let d := (a - b).hom
  let t : B ⊗[A] N →ₗ[A] B ⊗[A] M := -(show B ⊗[A] N →ₗ[B] B ⊗[A] M from s.rightRetraction.hom).restrictScalars A
  have hd (z : B ⊗[A] M) : d.lTensor B z = (F.map a).hom z - (F.map b).hom z := by
    change (a.hom - b.hom).lTensor B z = _
    rw [LinearMap.lTensor_sub]
    rfl
  have ht (z) : d.lTensor B (t (d.lTensor B z)) = d.lTensor B z := by
    have ht' : t (d.lTensor B z) = z - (show B ⊗[A] M from j.hom (s.leftRetraction.hom z)) := by
      rw [hd]
      change -s.rightRetraction.hom (_ - _) = _
      rw [map_sub, neg_sub]
      exact congrArg₂ (· - ·) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        s.bottom_rightRetraction) z) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        s.top_rightRetraction) z)
    rw [ht', map_sub, sub_eq_self, hd]
    exact sub_eq_zero.mpr (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom s.condition) _)
  let i := ModuleCat.ofHom d.ker.subtype
  have hi := ModuleCat.isLimitKernelFork i (a - b) (LinearMap.exact_subtype_ker_map d)
    d.ker.injective_subtype
  have hi' := ModuleCat.isLimitKernelFork (F.map i) (F.map a - F.map b)
    (show Function.Exact (F.map i).hom (F.map a - F.map b).hom from by
      intro z
      have hz : (F.map a - F.map b).hom z = d.lTensor B z := (hd z).symm
      rw [hz]
      exact tensorExact hp d t ht z)
    (tensorMono hp d t ht)
  apply preservesLimit_of_preserves_limit_cone (Preadditive.isLimitForkOfKernelFork
    (f := a) (g := b) hi)
  exact (isLimitMapConeForkEquiv F _).symm
    (Preadditive.isLimitForkOfKernelFork (f := F.map a) (g := F.map b) hi')

omit [Algebra A B] in
private lemma criterionAux (f : A →+* B) :
    let := f.toAlgebra
    Effective A B ↔ PureMap A B := by
  let := f.toAlgebra
  let F := ModuleCat.extendScalars.{u,u,u} f
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} f
  constructor
  · intro h
    let : (Comonad.comparison adj).IsEquivalence := h
    let : F.Faithful := CategoryTheory.Functor.Faithful.of_iso (Comonad.comparisonForget adj)
    intro X _ _
    exact (ModuleCat.mono_iff_injective _).mp (adj.unit_mono_of_L_faithful (ModuleCat.of A X))
  · intro hp
    let : F.Faithful := ⟨by
      intro M N a b hab
      apply ModuleCat.hom_ext
      ext x
      apply hp N
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hab) ((1 : B) ⊗ₜ[A] x)⟩
    let : F.ReflectsIsomorphisms := ⟨by
      intro M N a ha
      have : Mono a := F.mono_of_mono_map (f := a) inferInstance
      have : Epi a := F.epi_of_epi_map (f := a) inferInstance
      exact isIso_of_mono_of_epi a⟩
    let : Comonad.HasEqualizerOfIsCosplitPair F := ⟨by intros; infer_instance⟩
    let : Comonad.PreservesLimitOfIsCosplitPair F := ⟨fun a b _ => preserve f hp a b⟩
    exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms adj).eqv

private lemma criterion : Effective A B ↔ PureMap A B := by
  have h := criterionAux (algebraMap A B)
  have he : (algebraMap A B).toAlgebra = (inferInstance : Algebra A B) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [he] at h
  exact h

private lemma divReflect (hp : PureMap A B) (a b : A)
    (h : algebraMap A B a ∣ algebraMap A B b) : a ∣ b := by
  let J := Ideal.span ({a} : Set A)
  let q := Ideal.Quotient.mkₐ A J
  have ha : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨c,hc⟩ := h
  have hz : (1 : B) ⊗ₜ[A] q b = 0 := by
    calc
      _ = (b • (1 : B)) ⊗ₜ[A] q 1 := by
        rw [TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
      _ = (a • c) ⊗ₜ[A] q 1 := by rw [Algebra.smul_def, mul_one, hc, Algebra.smul_def]
      _ = 0 := by rw [TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one, ha, tmul_zero]
  have hb : q b = 0 := hp (A ⧸ J) (hz.trans (tmul_zero (A ⧸ J) (1 : B)).symm)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb)

private lemma regularExample :
    ∃ (f g : ℤ × ℤ →+* ZMod 2), ¬ Effective (f.eqLocus g) (ℤ × ℤ) := by
  let f := (Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ)
  let g := (Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ)
  refine ⟨f,g, fun h => ?_⟩
  let R := f.eqLocus g
  let a : R := ⟨(2,2), show f (2,2) = g (2,2) from rfl⟩
  let b : R := ⟨(2,0), show f (2,0) = g (2,0) from by decide⟩
  obtain ⟨c,hc⟩ := divReflect (criterion.mp h) a b ⟨(1,0), by rfl⟩
  have h₁ : (2 : ℤ) = 2 * c.val.1 := congrArg (fun x : R => x.val.1) hc
  have h₂ : (0 : ℤ) = 2 * c.val.2 := congrArg (fun x : R => x.val.2) hc
  have he : c.val = (1,0) := Prod.ext (by change c.val.1 = 1; omega)
    (by change c.val.2 = 0; omega)
  have hfg : f c.val = g c.val := c.property
  rw [he] at hfg
  exact (by decide : f (1,0) ≠ g (1,0)) hfg

private lemma regularInclusion (f g : ℤ × ℤ →+* ZMod 2) :
    IsRegularMono (CommRingCat.ofHom (algebraMap (f.eqLocus g) (ℤ × ℤ))) := by
  refine ⟨⟨⟨CommRingCat.of (ZMod 2), CommRingCat.ofHom f, CommRingCat.ofHom g,
    CommRingCat.hom_ext (RingHom.ext (fun x => x.property)), ?_⟩⟩⟩
  apply Fork.IsLimit.mk'
  intro s
  have h (x : s.pt) : s.ι.hom x ∈ f.eqLocus g :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x
  refine ⟨CommRingCat.ofHom (s.ι.hom.codRestrict (f.eqLocus g) h), ?_, ?_⟩
  · exact CommRingCat.hom_ext (RingHom.ext (fun x => rfl))
  · intro m hm
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) x)

private lemma pureFF (h : Module.FaithfullyFlat A B) : PureMap A B := by
  intro M _ _ x y hxy
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff A M (A := B) _).mp
  rw [tmul_sub, sub_eq_zero]
  exact hxy

private lemma splitPure (p : B →ₗ[A] A) (h1 : p 1 = 1) : PureMap A B := by
  intro M _ _ x y h
  have he := congrArg (fun z => (TensorProduct.lid A M) (p.rTensor M z)) h
  change TensorProduct.lid A M (p.rTensor M ((1 : B) ⊗ₜ[A] x)) =
    TensorProduct.lid A M (p.rTensor M ((1 : B) ⊗ₜ[A] y)) at he
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.lid_tmul, h1, one_smul, one_smul] at he
  exact he

private lemma badTensor :
    ∃ f : ℤ →ₗ[ℤ] ℤ, Function.Injective f ∧
      ¬ Function.Injective (f.lTensor (ℤ × ZMod 2)) := by
  let f := LinearMap.mul ℤ ℤ 2
  refine ⟨f, fun x y h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h, ?_⟩
  intro h
  let b : ℤ × ZMod 2 := (0,1)
  have hb : (2 : ℤ) • b = 0 := by decide
  have hz : b ⊗ₜ[ℤ] (1 : ℤ) = 0 := by
    apply h
    rw [LinearMap.lTensor_tmul, map_zero]
    change b ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) = 0
    rw [← TensorProduct.smul_tmul, hb, zero_tmul]
  have hb' := congrArg (TensorProduct.rid ℤ (ℤ × ZMod 2)) hz
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at hb'
  exact (by decide : b ≠ 0) hb'

end OMA.S_mo_366399

open OMA.S_mo_366399

theorem OMA.solution : type_of% @OMA.S_mo_366399.main := by
  refine ⟨?_, ?_, criterion.mpr (splitPure (LinearMap.fst ℤ ℤ (ZMod 2)) rfl), ?_, badTensor⟩
  · intro A B _ _ _
    refine ⟨criterion, fun h => ⟨criterion.mpr (pureFF h), ?_⟩⟩
    intro X Y Z _ _ _ _ _ _ f g
    exact Module.FaithfullyFlat.lTensor_exact_iff_exact A B f g
  · obtain ⟨f,g,h⟩ := regularExample
    exact ⟨f,g,regularInclusion f g,h⟩
  · intro h
    obtain ⟨f,hf,hn⟩ := badTensor
    exact hn (Module.Flat.lTensor_preserves_injective_linearMap f hf)
