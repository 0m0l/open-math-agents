import OMAStatements.S_mo_455091

/-!
Source: https://mathoverflow.net/questions/455091
Credit: @Cameron-Lyons (Codex)

A nonzero finite module of relative differentials has a nonzero
functional to a residue field. It produces two different infinitesimal
points with the same composite. Thus dual injectivity makes the
diagonal open. Constant lifts of ordinary points also make it
surjective. The resulting monomorphism gives a closed immersion by
properness. For a locally closed immersion pull the open neighborhood
of a possibly different test map back to the universal target first.
-/

namespace OMA.S_mo_455091
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped Classical

variable {X Y A B T : Scheme.{u}}

section Infinitesimals

open TrivSqZeroExt

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The ordinary point given by a maximal quotient, moved in the
direction specified by a linear functional on the cotangent module. -/
def perturb (R : Type u) [CommRing R] [Algebra R S]
    (I : Ideal S) (w : KaehlerDifferential R S →ₗ[S] S ⧸ I) :
    S →+* DualNumber (S ⧸ I) where
  toFun s := inl (Ideal.Quotient.mk I s) + inr (w (KaehlerDifferential.D R S s))
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [Derivation.map_one_eq_zero]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp [Derivation.leibniz, Algebra.smul_def,Ideal.Quotient.algebraMap_eq,mul_comm]
      rfl

theorem affine_test [Algebra R S] [Algebra.FiniteType R S]
    (h : ∀ (L : Type u) [Field L] (x y : S →+* DualNumber L),
      x.comp (algebraMap R S) = y.comp (algebraMap R S) → x = y) :
    Algebra.FormallyUnramified R S := by
  constructor
  by_contra hn
  let := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨I,w,hi,hw⟩ := Module.exists_surjective_quotient_of_finite S (KaehlerDifferential R S)
  obtain ⟨J,hj,hle⟩ := Ideal.exists_le_maximal I hi
  let : Field (S ⧸ J) := Ideal.Quotient.field J
  let t := (Ideal.Quotient.factorₐ S hle).toLinearMap.comp w
  have surj : Function.Surjective t := (Ideal.Quotient.factor_surjective hle).comp hw
  have he : perturb R J t = perturb R J 0 := by
    apply h
    ext r
    · rfl
    · simp [perturb,Derivation.map_algebraMap]
  have van : t = 0 := by
    apply LinearMap.ker_eq_top.mp
    rw [← top_le_iff,← KaehlerDifferential.span_range_derivation R S,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    have he' := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he s)
    simpa [perturb,LinearMap.mem_ker] using he'
  obtain ⟨a,ha⟩ := surj 1
  rw [van,LinearMap.zero_apply] at ha
  exact zero_ne_one ha

end Infinitesimals

theorem no_ramification (f : X ⟶ Y) [LocallyOfFiniteType f]
    (h : dualInjective f) : FormallyUnramified f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  let g := f.appLE U V e
  let := g.hom.toAlgebra
  let : Algebra.FiniteType Γ(Y,U) Γ(X,V) := f.finiteType_appLE hU hV e
  apply affine_test
  intro L _ x y he
  have cmp : g ≫ CommRingCat.ofHom x = g ≫ CommRingCat.ofHom y :=
    CommRingCat.hom_ext he
  have z := h L (a₁ := Spec.map (CommRingCat.ofHom x) ≫ hV.fromSpec)
    (a₂ := Spec.map (CommRingCat.ofHom y) ≫ hV.fromSpec)
    (by simp only [Category.assoc,← hU.SpecMap_appLE_fromSpec f hV e,
      ← Spec.map_comp_assoc, show f.appLE U V e = g from rfl,cmp])
  rw [cancel_mono,Spec.map_inj] at z
  exact congrArg CommRingCat.Hom.hom z

theorem fields (f : X ⟶ Y) (h : dualInjective f) (L : Type u) [Field L] :
    Function.Injective (fun x : Spec (.of L) ⟶ X => x ≫ f) := by
  let i := CommRingCat.ofHom (TrivSqZeroExt.inlHom L L)
  let r := CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom
  have hr : i ≫ r = 𝟙 _ := by ext x; rfl
  have hi : Spec.map r ≫ Spec.map i = 𝟙 _ := by rw [← Spec.map_comp,hr,Spec.map_id]
  intro x y hxy
  have h' : Spec.map i ≫ x = Spec.map i ≫ y :=
    h L (by simp only [Category.assoc,hxy])
  calc
    x = Spec.map r ≫ Spec.map i ≫ x := by rw [← Category.assoc,hi,Category.id_comp]
    _ = Spec.map r ≫ Spec.map i ≫ y := by rw [h']
    _ = y := by rw [← Category.assoc,hi,Category.id_comp]

theorem dual_mono (f : X ⟶ Y) [LocallyOfFiniteType f] :
    Mono f ↔ dualInjective f := by
  constructor
  · intro hf L _ x y e
    exact (cancel_mono f).mp e
  intro h
  have hu := no_ramification f h
  have hd : Surjective (pullback.diagonal f) :=
    ((tfae_universallyInjective f).out 1 3).mp (fields f h)
  have ho : IsOpenImmersion (pullback.diagonal f) := inferInstance
  rw [← pullback.isIso_diagonal_iff,isIso_iff_isOpenImmersion_and_surjective]
  exact ⟨ho,hd⟩

theorem via_universal {p : X ⟶ T} {q : A ⟶ T} {a : X ⟶ A}
    (h : isAlbanese p q a) : dualInjective a ↔ distinguishes p := by
  obtain ⟨hq,ha,hs⟩ := h
  constructor
  · intro hd L _ x y _ hn
    exact ⟨A,q,a,hq,ha,fun he => hn (hd L he)⟩
  intro hd L _ x y he
  change x ≫ a = y ≫ a at he
  by_contra hn
  have hb : x ≫ p = y ≫ p := by rw [← ha,← Category.assoc,he,Category.assoc]
  obtain ⟨B,r,b,hr,hb',hne⟩ := hd L x y hb hn
  obtain ⟨f,⟨_,hf⟩,_⟩ := hs B r hr b hb'
  apply hne
  rw [← hf,← Category.assoc,he,Category.assoc]

theorem via_proper {p : X ⟶ T} {q : A ⟶ T} {a : X ⟶ A}
    (h : isAlbanese p q a) : IsProper a ↔ IsProper p := by
  have hq := h.1.1
  have ha := h.2.1
  rw [← ha]
  exact IsProper.comp_iff.symm

theorem closed_test {p : X ⟶ T} {q : A ⟶ T} {a : X ⟶ A} [LocallyOfFiniteType p]
    (h : isAlbanese p q a) :
    IsClosedImmersion a ↔ IsProper p ∧ distinguishes p := by
  have : LocallyOfFiniteType (a ≫ q) := h.2.1.symm ▸ ‹LocallyOfFiniteType p›
  have := locallyOfFiniteType_of_comp a q
  rw [IsClosedImmersion.iff_isProper_and_mono, via_proper h, dual_mono, via_universal h]

theorem open_factor {U : Scheme.{u}} (a : X ⟶ A) [Mono a]
    (g : X ⟶ U) [IsProper g] (i : U ⟶ B) [IsOpenImmersion i]
    (h : A ⟶ B) [IsSeparated h] (he : a ≫ h = g ≫ i) : IsImmersion a := by
  let v := pullback.lift a g he
  have hv : v ≫ pullback.fst h i = a := pullback.lift_fst _ _ _
  have hm : Mono v := by
    constructor
    intro Z x y hxy
    apply (cancel_mono a).mp
    rw [← hv,← Category.assoc,hxy,Category.assoc]
  have hp : IsProper (v ≫ pullback.snd h i) := by
    rw [show v ≫ pullback.snd h i = g from pullback.lift_snd _ _ _]
    infer_instance
  have ht : IsProper v := IsProper.of_comp v (pullback.snd h i)
  have := (IsClosedImmersion.iff_isProper_and_mono v).mpr ⟨ht,hm⟩
  rw [← hv]
  infer_instance

theorem locally_closed_test {p : X ⟶ T} {q : A ⟶ T} {a : X ⟶ A}
    [LocallyOfFiniteType p] (h : isAlbanese p q a) :
    IsImmersion a ↔ properNearImage p ∧ distinguishes p := by
  have : LocallyOfFiniteType (a ≫ q) := h.2.1.symm ▸ ‹LocallyOfFiniteType p›
  have := locallyOfFiniteType_of_comp a q
  constructor
  · intro ha
    have hm : Mono a := inferInstance
    refine ⟨?_,(via_universal h).mp ((dual_mono a).mp hm)⟩
    exact ⟨A,_,q,a.coborderRange.ι,a.liftCoborder,h.1,inferInstance,inferInstance,
      by rw [Scheme.Hom.liftCoborder_ι,h.2.1]⟩
  · rintro ⟨⟨B,U,r,i,g,hr,hi,hg,he⟩,hd⟩
    have hm := (dual_mono a).mpr ((via_universal h).mpr hd)
    obtain ⟨f,⟨hf,hb⟩,_⟩ := h.2.2 B r hr (g ≫ i) he
    have hq := h.1.1
    have : IsSeparated (f ≫ r) := by rw [hf];infer_instance
    have := IsSeparated.of_comp f r
    exact open_factor a g i f hb

theorem embeddingTest :
    (∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [LocallyOfFiniteType f],
      Mono f ↔ dualInjective f) ∧
    (∀ (K : Type u) [Field K] (X A : Scheme.{u})
      (p : X ⟶ Spec (.of K)) (q : A ⟶ Spec (.of K)) (a : X ⟶ A)
      [LocallyOfFiniteType p], isAlbanese p q a →
        (IsClosedImmersion a ↔ IsProper p ∧ distinguishes p) ∧
        (IsImmersion a ↔ properNearImage p ∧ distinguishes p)) := by
  refine ⟨fun _ _ f _ => dual_mono f,?_⟩
  intro K _ X A p q a _ h
  exact ⟨closed_test h,locally_closed_test h⟩

end
end OMA.S_mo_455091

open OMA.S_mo_455091

theorem OMA.solution : type_of% @OMA.S_mo_455091.main := by
  exact embeddingTest
