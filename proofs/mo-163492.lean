import OMAStatements.S_mo_163492

open OMA.S_mo_163492
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_163492

universe u

lemma arrowQC (X : EtaleGroupoid.{u}) : QuasiCompact X.src ∧ QuasiCompact X.tgt := by
  let d := pullback.lift X.src X.tgt X.over_base
  have : IsProper d := X.separated
  have : QuasiCompact X.base := X.finiteType.2
  constructor
  · simpa only [d, pullback.lift_fst] using (inferInstance : QuasiCompact (d ≫ pullback.fst X.base X.base))
  · simpa only [d, pullback.lift_snd] using (inferInstance : QuasiCompact (d ≫ pullback.snd X.base X.base))

lemma finiteEtale {U V : Scheme.{u}} (f : U ⟶ V)
    [Etale f] [QuasiCompact f] {K : Type u} [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ V) :
    Finite {x : Spec (CommRingCat.of K) ⟶ U // x ≫ f = y} := by
  let S := Spec (CommRingCat.of K)
  let p : pullback f y ⟶ S := pullback.snd f y
  have : Etale p := inferInstanceAs (Etale (pullback.snd f y))
  have : LocallyQuasiFinite p := by
    constructor
    intro A hA B hB e
    have h := p.etale_appLE hA hB e
    algebraize [(p.appLE A B e).hom]
    exact RingHom.quasiFinite_algebraMap.mpr inferInstance
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.snd f y))
  let k : S := IsLocalRing.closedPoint K
  have hfin := p.finite_preimage_singleton k
  have : Finite (pullback f y : Scheme) := by
    have he : p ⁻¹' {k} = Set.univ := by
      ext z
      simp [Subsingleton.elim (p z) k]
    exact Set.finite_univ_iff.mp (he ▸ hfin)
  let liftPoint (x : {x : S ⟶ U // x ≫ f = y}) :
      {z : S ⟶ pullback f y // z ≫ p = 𝟙 S} :=
    ⟨pullback.lift x.1 (𝟙 S) (by simpa using x.2), by exact pullback.lift_snd _ _ _⟩
  have : Finite {z : S ⟶ pullback f y // z ≫ p = 𝟙 S} :=
    Finite.of_equiv _ (pointEquivClosedPoint p).symm
  apply Finite.of_injective liftPoint
  intro a b hab
  apply Subtype.ext
  simpa only [liftPoint, pullback.lift_fst] using congrArg (fun z => z.val ≫ pullback.fst f y) hab

lemma pointSurj {U : Scheme.{u}} {P : SchemePresheaf.{u}}
    (a : SchemeYoneda.obj U ⟶ P) [Presheaf.IsLocallySurjective Scheme.etaleTopology a]
    (K : Type u) [Field K] [IsAlgClosed K] :
    Function.Surjective (a.app (op (Spec (CommRingCat.of K)))) := by
  let S := Spec (CommRingCat.of K)
  intro s
  obtain ⟨V, v, ⟨t, ht⟩, l, hl⟩ := (Scheme.geometricFiber K).jointly_surjective _
    (Presheaf.imageSieve_mem Scheme.etaleTopology a s) (𝟙 S)
  change S ⟶ V at l
  change V ⟶ S at v
  change l ≫ v = 𝟙 S at hl
  refine ⟨l ≫ t, ?_⟩
  change a.app (op V) t = P.map v.op s at ht
  change a.app (op S) ((SchemeYoneda.obj U).map l.op t) = s
  rw [NatTrans.naturality_apply, ht, ← Functor.map_comp_apply, ← op_comp, hl, op_id]
  exact P.map_id_apply _ _

lemma finiteCoarse {M N : AlgebraicSpace.{u}} (g : M.presheaf ⟶ N.presheaf)
    (hg : SpaceQuasiFinite g) (K : Type u) [Field K] [IsAlgClosed K]
    (n : N.presheaf.obj (op (Spec (CommRingCat.of K)))) :
    Finite {m // g.app (op (Spec (CommRingCat.of K))) m = n} := by
  let S := Spec (CommRingCat.of K)
  let y : SchemeYoneda.obj S ⟶ N.presheaf := yonedaEquiv.symm n
  obtain ⟨U, a, ha, p, hp, hpf⟩ := hg S y
  have := ha.2
  have := hpf.2.2 K (𝟙 S)
  let send (x : {x : S ⟶ U // x ≫ p = 𝟙 S}) : {m // g.app (op S) m = n} :=
    ⟨yonedaEquiv (yoneda.map x.1 ≫ a ≫ pullback.fst g y), by
      rw [← yonedaEquiv_comp]
      simp only [Category.assoc, pullback.condition]
      rw [← Category.assoc a, ← hp, ← Category.assoc, ← Functor.map_comp, x.2]
      rw [yoneda.map_id, Category.id_comp]
      exact Equiv.apply_symm_apply yonedaEquiv n⟩
  apply Finite.of_surjective send
  intro m
  have hm : yonedaEquiv.symm m.1 ≫ g = y := by
    rw [yonedaEquiv_symm_naturality_right, m.2]
  let b := pullback.lift (yonedaEquiv.symm m.1) (𝟙 (yoneda.obj S)) (by simpa using hm)
  obtain ⟨x, hx⟩ := pointSurj a K (yonedaEquiv b)
  have hxb : yoneda.map x ≫ a = b := by
    apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using hx
  have hxp : x ≫ p = 𝟙 S := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hp, ← Category.assoc, hxb, pullback.lift_snd]
    exact (yoneda.map_id S).symm
  refine ⟨⟨x, hxp⟩, Subtype.ext ?_⟩
  change yonedaEquiv (yoneda.map x ≫ a ≫ pullback.fst g y) = m.1
  rw [← Category.assoc, hxb, pullback.lift_fst, Equiv.apply_symm_apply]

end OMA.P_mo_163492

open OMA.P_mo_163492

theorem OMA.solution : type_of% @OMA.S_mo_163492.main := by
  classical
  intro X Y f M N qX qY g hX hY induced hg
  have : Etale X.src := X.src_etale
  have : Etale Y.src := Y.src_etale
  have : Etale Y.tgt := Y.tgt_etale
  have : QuasiCompact X.src := (arrowQC X).1
  have : QuasiCompact Y.tgt := (arrowQC Y).2
  have : LocallyOfFiniteType X.base := X.finiteType.1
  have : QuasiCompact X.base := X.finiteType.2
  have : CompactSpace X.U := QuasiCompact.compactSpace_of_compactSpace X.base
  have : IsLocallyNoetherian X.U := LocallyOfFiniteType.isLocallyNoetherian X.base
  have : IsNoetherian X.U := {}
  have : LocallyOfFiniteType (f.obj ≫ Y.base) := f.over_base ▸ X.finiteType.1
  have : LocallyOfFiniteType f.obj := locallyOfFiniteType_of_comp f.obj Y.base
  have : QuasiCompact f.obj := inferInstance
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro K _ _ y
  let S := Spec (CommRingCat.of K)
  let n := qY.app (op S) y
  let B := {m // g.app (op S) m = n}
  have : Finite B := finiteCoarse g hg K n
  let x₀ (m : B) := ((hX.2.2 K).1 m.1).choose
  have hx₀ (m : B) : qX.app (op S) (x₀ m) = m.1 := ((hX.2.2 K).1 m.1).choose_spec
  have (m : B) : Finite {r : S ⟶ X.R // r ≫ X.src = x₀ m} := finiteEtale X.src (x₀ m)
  have : Finite {r : S ⟶ Y.R // r ≫ Y.tgt = y} := finiteEtale Y.tgt y
  let P := pullback f.obj Y.src
  let A := {z : S ⟶ P // z ≫ pullback.snd f.obj Y.src ≫ Y.tgt = y}
  have hm (z : A) : g.app (op S) (qX.app (op S) (z.1 ≫ pullback.fst _ _)) = n := by
    have hi (x : S ⟶ X.U) : g.app (op S) (qX.app (op S) x) = qY.app (op S) (x ≫ f.obj) :=
      congrArg (fun a => a.app (op S) x) induced
    have he (r : S ⟶ Y.R) : qY.app (op S) (r ≫ Y.src) = qY.app (op S) (r ≫ Y.tgt) :=
      congrArg (fun a => a.app (op S) r) hY.1
    rw [hi, Category.assoc, pullback.condition, ← Category.assoc, he, Category.assoc, z.2]
  let m (z : A) : B := ⟨_, hm z⟩
  have hr (z : A) := ((hX.2.2 K).2 (x₀ (m z)) (z.1 ≫ pullback.fst _ _)).mp (hx₀ (m z))
  let enc (z : A) :
      (Σ b : B, {r : S ⟶ X.R // r ≫ X.src = x₀ b}) × {r : S ⟶ Y.R // r ≫ Y.tgt = y} :=
    (⟨m z, ⟨(hr z).choose, (hr z).choose_spec.1⟩⟩,
      ⟨z.1 ≫ pullback.snd _ _, by simpa only [Category.assoc] using z.2⟩)
  apply Finite.of_injective enc
  intro z w h
  apply Subtype.ext
  apply pullback.hom_ext
  · have hh := congrArg (fun t => t.1.2.val ≫ X.tgt) h
    exact (hr z).choose_spec.2.symm.trans (hh.trans (hr w).choose_spec.2)
  · exact congrArg (fun t => t.2.val) h
