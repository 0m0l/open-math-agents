import OMAStatements.S_mo_163492

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_163492
universe u

namespace ChartProof

lemma specSections {K : Type u} [Field K] {A : CommRingCat.{u}}
    (f : CommRingCat.of K ⟶ A) (hf : Etale (Spec.map f)) :
    Finite {x : Spec (.of K) ⟶ Spec A // x ≫ Spec.map f = 𝟙 _} := by
  let : Algebra K A := f.hom.toAlgebra
  have : Algebra.Etale K A := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hf
  have := Algebra.FormallyUnramified.finite_of_free K A
  let F : {x : Spec (.of K) ⟶ Spec A // x ≫ Spec.map f = 𝟙 _} → (A →ₐ[K] K) :=
    fun x => ⟨(Spec.preimage x.val).hom, by
      have h := x.property
      rw [← Spec.map_preimage x.val, ← Spec.map_comp] at h
      have e : f ≫ Spec.preimage x.val = 𝟙 _ := Spec.map_injective (h.trans (Spec.map_id _).symm)
      exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp e)⟩
  apply Finite.of_injective F
  intro x y h
  apply Subtype.ext
  rw [← Spec.map_preimage x.val, ← Spec.map_preimage y.val]
  congr 1
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

lemma affSections {K : Type u} [Field K] {X : Scheme.{u}} [IsAffine X]
    (p : X ⟶ Spec (.of K)) [Etale p] :
    Finite {x : Spec (.of K) ⟶ X // x ≫ p = 𝟙 _} := by
  have h := specSections (Spec.preimage (X.isoSpec.inv ≫ p)) (by
    rw [Spec.map_preimage]
    infer_instance)
  rw [Spec.map_preimage] at h
  exact Finite.of_injective (fun x => (⟨x.val ≫ X.isoSpec.hom, by
    simp [x.property]⟩ :
    {z : Spec (.of K) ⟶ _ // z ≫ X.isoSpec.inv ≫ p = 𝟙 _}))
    (fun x y e => Subtype.ext ((cancel_mono X.isoSpec.hom).mp (congrArg Subtype.val e)))

lemma sections {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [Etale p] [QuasiCompact p] :
    Finite {x : Spec (.of K) ⟶ X // x ≫ p = 𝟙 _} := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  let C := X.affineCover.finiteSubcover
  have h (i : C.I₀) := affSections (C.f i ≫ p)
  apply Finite.of_surjective (fun z : Σ i : C.I₀,
      {x : Spec (.of K) ⟶ C.X i // x ≫ C.f i ≫ p = 𝟙 _} =>
    (⟨z.2.val ≫ C.f z.1, by rw [Category.assoc]; exact z.2.property⟩ :
      {x : Spec (.of K) ⟶ X // x ≫ p = 𝟙 _}))
  intro x
  obtain ⟨i, a, ha⟩ := C.exists_eq (x.val default)
  have hr : Set.range x.val ⊆ Set.range (C.f i) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨a, ha.trans (congrArg x.val (Subsingleton.elim _ _))⟩
  exact ⟨⟨i, IsOpenImmersion.lift (C.f i) x.val hr, by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, x.property]⟩,
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩

lemma fibers {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Y) [Etale p] [QuasiCompact p] (y : Spec (.of K) ⟶ Y) :
    Finite {x : Spec (.of K) ⟶ X // x ≫ p = y} := by
  have := sections (pullback.snd p y)
  apply Finite.of_surjective (fun z : {z : Spec (.of K) ⟶ pullback p y //
      z ≫ pullback.snd p y = 𝟙 _} =>
    (⟨z.val ≫ pullback.fst p y, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, z.property, Category.id_comp]⟩ :
      {x : Spec (.of K) ⟶ X // x ≫ p = y}))
  intro x
  exact ⟨⟨pullback.lift x.val (𝟙 _) (by simp [x.property]), pullback.lift_snd ..⟩,
    Subtype.ext (pullback.lift_fst ..)⟩

lemma atlasSurj {K : Type u} [Field K] [IsAlgClosed K] {U : Scheme.{u}}
    {P : SchemePresheaf.{u}} {a : SchemeYoneda.obj U ⟶ P} (ha : AlgebraicSpaceAtlas a) :
    Function.Surjective (a.app (op (Spec (.of K)))) := by
  intro z
  have h := ha.2.imageSieve_mem z
  obtain ⟨V, i, ⟨t, ht⟩, j, hj⟩ := (Scheme.geometricFiber K).jointly_surjective _ h (𝟙 _)
  change Spec (.of K) ⟶ V at j
  change j ≫ i = 𝟙 _ at hj
  refine ⟨(SchemeYoneda.obj U).map j.op t, ?_⟩
  rw [a.naturality_apply, ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hj]
  simp

lemma chart (X : EtaleGroupoid.{u}) : CompactSpace X.U ∧ QuasiSeparatedSpace X.U := by
  have := X.finiteType.1
  have := X.finiteType.2
  have := QuasiCompact.compactSpace_of_compactSpace X.base
  have : IsNoetherian X.U := { __ := LocallyOfFiniteType.isLocallyNoetherian X.base }
  exact ⟨inferInstance, inferInstance⟩

lemma qcSrc (X : EtaleGroupoid.{u}) : QuasiCompact X.src := by
  have := X.finiteType.2
  have := X.separated
  have h : QuasiCompact (pullback.lift X.src X.tgt X.over_base ≫
      pullback.fst X.base X.base) := by infer_instance
  simpa only [pullback.lift_fst] using h

lemma qcTgt (X : EtaleGroupoid.{u}) : QuasiCompact X.tgt := by
  have := X.finiteType.2
  have := X.separated
  have h : QuasiCompact (pullback.lift X.src X.tgt X.over_base ≫
      pullback.snd X.base X.base) := by infer_instance
  simpa only [pullback.lift_snd] using h

lemma coarse {M N : AlgebraicSpace.{u}} {g : M.presheaf ⟶ N.presheaf}
    (hg : SpaceQuasiFinite g) {K : Type u} [Field K] [IsAlgClosed K]
    (y : N.presheaf.obj (op (Spec (.of K)))) :
    Finite {x : M.presheaf.obj (op (Spec (.of K))) // g.app _ x = y} := by
  let T := Spec (.of K)
  let b : SchemeYoneda.obj T ⟶ N.presheaf := yonedaEquiv.symm y
  obtain ⟨U, a, ha, p, hp, _, _, hf⟩ := hg T b
  have := hf K (𝟙 T)
  let F : (T ⟶ U) → M.presheaf.obj (op T) :=
    fun t => (pullback.fst g b).app _ (a.app _ t)
  suffices h : Set.Finite {x : M.presheaf.obj (op T) | g.app _ x = y} from h
  apply (Set.finite_range (fun t : {t : T ⟶ U // t ≫ p = 𝟙 T} => F t.val)).subset
  intro x hx
  change g.app _ x = y at hx
  let c : SchemeYoneda.obj T ⟶ M.presheaf := yonedaEquiv.symm x
  have hc : c ≫ g = 𝟙 _ ≫ b := by
    rw [Category.id_comp]
    apply yonedaEquiv.injective
    change g.app _ (yonedaEquiv c) = yonedaEquiv b
    simpa [c, b] using hx
  let d := pullback.lift c (𝟙 _) hc
  obtain ⟨t, ht⟩ := atlasSurj (K := K) ha (yonedaEquiv d)
  have he : t ≫ p = 𝟙 T := by
    have e := congrArg (fun m : SchemeYoneda.obj U ⟶ SchemeYoneda.obj T =>
      m.app (op (Spec (.of K))) t) hp
    change t ≫ p = (pullback.snd g b).app _ (a.app _ t) at e
    rw [ht] at e
    exact e.trans (congrArg (fun m : SchemeYoneda.obj T ⟶ SchemeYoneda.obj T =>
      m.app (op T) (𝟙 T)) (show d ≫ pullback.snd g b = 𝟙 _ from pullback.lift_snd ..))
  refine ⟨⟨t, he⟩, ?_⟩
  change (pullback.fst g b).app _ (a.app _ t) = x
  rw [ht]
  change yonedaEquiv (d ≫ pullback.fst g b) = x
  rw [show d ≫ pullback.fst g b = c from pullback.lift_fst ..]
  exact yonedaEquiv.apply_symm_apply x

lemma qFiber (X : EtaleGroupoid.{u}) {M : AlgebraicSpace.{u}}
    {q : SchemeYoneda.obj X.U ⟶ M.presheaf} (h : IsCoarse X M q)
    {K : Type u} [Field K] [IsAlgClosed K] (m : M.presheaf.obj (op (Spec (.of K)))) :
    Finite {x : Spec (.of K) ⟶ X.U // q.app _ x = m} := by
  obtain ⟨x, hx⟩ := (h.2.2 K).1 m
  change Spec (.of K) ⟶ X.U at x
  have := qcSrc X
  have := X.src_etale
  have := fibers X.src x
  suffices hs : Set.Finite {y : Spec (.of K) ⟶ X.U | q.app _ y = m} from hs
  apply (Set.finite_range (fun r : {r : Spec (.of K) ⟶ X.R // r ≫ X.src = x} =>
    r.val ≫ X.tgt)).subset
  intro y hy
  obtain ⟨r, hr, hr'⟩ := ((h.2.2 K).2 x y).mp (hx.trans (Eq.symm hy))
  exact ⟨⟨r, hr⟩, hr'⟩

end ChartProof

open ChartProof

theorem OMA.solution : type_of% @OMA.S_mo_163492.main := by
  intro X Y f M N qX qY g hX hY induced hg
  have := X.finiteType.1
  have := Y.finiteType.1
  have hcomp : LocallyOfFiniteType (f.obj ≫ Y.base) := by
    rw [f.over_base]
    infer_instance
  have := locallyOfFiniteType_of_comp f.obj Y.base
  have := Y.src_etale
  have := Y.tgt_etale
  have := qcSrc Y
  have := qcTgt Y
  have := (chart X).1
  have := (chart Y).2
  have : QuasiCompact f.obj := by infer_instance
  refine ⟨by infer_instance, by infer_instance, ?_⟩
  intro K _ _ y
  let T := Spec (.of K)
  let m := qY.app (op T) y
  let B := {z : M.presheaf.obj (op T) // g.app _ z = m}
  have hb : Finite B := coarse hg m
  have hx (b : B) : Finite {x : T ⟶ X.U // qX.app _ x = b.val} := qFiber X hX b.val
  have hr := fibers Y.tgt y
  let D := {w : T ⟶ pullback f.obj Y.src //
    w ≫ pullback.snd f.obj Y.src ≫ Y.tgt = y}
  let x (w : D) := w.val ≫ pullback.fst f.obj Y.src
  let r (w : D) := w.val ≫ pullback.snd f.obj Y.src
  have rt (w : D) : r w ≫ Y.tgt = y := (Category.assoc ..).trans w.property
  have eq (w : D) : g.app _ (qX.app (op T) (x w)) = m := by
    have e := congrArg (fun a : SchemeYoneda.obj X.U ⟶ N.presheaf =>
      a.app (op T) (x w)) induced
    change g.app _ (qX.app (op T) (x w)) = qY.app _ (x w ≫ f.obj) at e
    apply e.trans
    apply ((hY.2.2 K).2 (x w ≫ f.obj) y).mpr
    exact ⟨r w, by simp only [x, r, Category.assoc, pullback.condition], rt w⟩
  let F : D → (Σ b : B, {a : T ⟶ X.U // qX.app _ a = b.val}) ×
      {s : T ⟶ Y.R // s ≫ Y.tgt = y} :=
    fun w => (⟨⟨_, eq w⟩, x w, rfl⟩, ⟨r w, rt w⟩)
  apply Finite.of_injective F
  intro v w e
  apply Subtype.ext
  apply pullback.hom_ext
  · exact congrArg (fun z => z.1.2.val) e
  · exact congrArg (fun z => z.2.val) e
