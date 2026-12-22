import OMAStatements.S_mo_220703

namespace OMA.S_mo_220703

open CategoryTheory TopologicalSpace Set

universe u

variable {X : Type u} [TopologicalSpace X]

private theorem domains_iff {U V : Opens X} (S : Sieve U) (f : V ⟶ U) :
    V ∈ domains S ↔ S f :=
  ⟨fun ⟨g, hg⟩ => Subsingleton.elim g f ▸ hg, fun hf => ⟨f, hf⟩⟩

private theorem generate_le {K : ∀ U : Opens X, Sieve U → Prop}
    {J : GrothendieckTopology (Opens X)}
    (h : ∀ (U : Opens X) (S : Sieve U), K U S → S ∈ J U) : generatedBy K ≤ J :=
  sInf_le h

private theorem generator_mem {K : ∀ U : Opens X, Sieve U → Prop}
    {U : Opens X} {S : Sieve U} (h : K U S) : S ∈ generatedBy K U :=
  (GrothendieckTopology.mem_sInf _ _).mpr fun _ hJ => hJ U S h

private theorem finite_refine {U V : Opens X} {S : Sieve U}
    (h : FiniteSubfamily S V) (f : V ⟶ U) : FiniteSubfamily (S.pullback f) V := by
  classical
  obtain ⟨F, hF, hc⟩ := h
  refine ⟨F.image (fun W => W ⊓ V), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨g, hg⟩ := hF W hW
    refine (domains_iff _ (homOfLE inf_le_right)).mpr ?_
    change S (homOfLE inf_le_right ≫ f)
    exact (domains_iff S _).mp ⟨homOfLE inf_le_left ≫ g,
      S.downward_closed hg (homOfLE inf_le_left)⟩
  · intro x hx
    obtain ⟨W, hW, hxW⟩ := hc x hx
    exact ⟨W ⊓ V, Finset.mem_image_of_mem _ hW, ⟨hxW, hx⟩⟩

private def exactFinite (X : Type u) [TopologicalSpace X] :
    GrothendieckTopology (Opens X) where
  sieves U := {S | FiniteSubfamily S U}
  top_mem' U := by
    classical
    refine ⟨{U}, ?_, fun x hx => ⟨U, by simp, hx⟩⟩
    intro W hW
    rw [Finset.mem_singleton.mp hW]
    exact ⟨𝟙 U, trivial⟩
  pullback_stable' U V S f h := by
    obtain ⟨F, hF, hc⟩ : FiniteSubfamily S U := h
    exact finite_refine ⟨F, hF, fun x hx => hc x (f.le hx)⟩ f
  transitive' U S hS R hR := by
    classical
    obtain ⟨F, hF, hc⟩ : FiniteSubfamily S U := hS
    have hlocal (W : {W // W ∈ F}) :
        ∃ G : Finset (Opens X), (∀ Q ∈ G, Q ∈ domains R) ∧
          ∀ x ∈ W.1, ∃ Q ∈ G, x ∈ Q := by
      obtain ⟨f, hf⟩ := hF W.1 W.2
      obtain ⟨G, hG, hcov⟩ : FiniteSubfamily (R.pullback f) W.1 := hR hf
      refine ⟨G, ?_, hcov⟩
      intro Q hQ
      obtain ⟨g, hg⟩ := hG Q hQ
      exact ⟨g ≫ f, hg⟩
    choose G hG hcov using hlocal
    refine ⟨F.attach.biUnion G, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨W, _, hQW⟩ := Finset.mem_biUnion.mp hQ
      exact hG W Q hQW
    · intro x hx
      obtain ⟨W, hW, hxW⟩ := hc x hx
      obtain ⟨Q, hQ, hxQ⟩ := hcov ⟨W, hW⟩ x hxW
      exact ⟨Q, Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hQ⟩, hxQ⟩

private theorem mem_finite {U : Opens X} {S : Sieve U} :
    S ∈ finiteTopology X U ↔ FiniteSubfamily S U :=
  ⟨fun h => (generate_le (J := exactFinite X) fun _ _ hs => hs) U h,
    fun h => generator_mem (K := fun U S => FiniteSubfamily S U) h⟩

private theorem finite_le_local : finiteTopology X ≤ locallyFiniteTopology X := by
  apply generate_le
  intro U S h
  classical
  obtain ⟨F, hF, hcov⟩ := h
  exact generator_mem (K := fun _ S => LocallyFiniteCover S)
    ⟨{W // W ∈ F}, Subtype.val, fun W => hF W.1 W.2, locallyFinite_of_finite _,
      fun x hx => let ⟨W, hW, hxW⟩ := hcov x hx; ⟨⟨W, hW⟩, hxW⟩⟩

private theorem local_le_usual : locallyFiniteTopology X ≤ Opens.grothendieckTopology X := by
  apply generate_le
  intro U S h
  obtain ⟨I, V, hV, _, hcov⟩ := h
  intro x hx
  obtain ⟨i, hi⟩ := hcov x hx
  obtain ⟨f, hf⟩ := hV i
  exact ⟨V i, f, hf, hi⟩

private theorem local_eq_usual (hpara : ∀ U : Opens X, ParacompactSpace U) :
    locallyFiniteTopology X = Opens.grothendieckTopology X := by
  apply le_antisymm local_le_usual
  intro U S hS
  let _ := hpara U
  let I := {W // W ∈ domains S}
  let A : I → Set U := fun W => (Subtype.val : U → X) ⁻¹' (W.1 : Set X)
  have hA : ⋃ i, A i = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨W, f, hf, hx⟩ := hS x.1 x.2
    exact mem_iUnion.mpr ⟨⟨W, f, hf⟩, hx⟩
  obtain ⟨B, hBopen, hBcov, hBlf, hBA⟩ :=
    precise_refinement A (fun i => i.1.isOpen.preimage continuous_subtype_val) hA
  let V : I → Opens X := fun i =>
    ⟨(Subtype.val : U → X) '' B i, U.isOpen.isOpenMap_subtype_val _ (hBopen i)⟩
  apply generator_mem (K := fun _ S => LocallyFiniteCover S)
  refine ⟨I, V, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf⟩ := i.2
    have hi : V i ≤ i.1 := by
      rintro x ⟨y, hy, rfl⟩
      exact hBA i hy
    exact ⟨homOfLE hi ≫ f, S.downward_closed hf (homOfLE hi)⟩
  · have hBV (i : I) : (Subtype.val : U → X) ⁻¹' (V i : Set X) = B i :=
      preimage_image_eq _ Subtype.val_injective
    simpa only [hBV] using hBlf
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp hBcov (⟨x, hx⟩ : U))
    exact ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩

private theorem finite_eq_iff_compact :
    finiteTopology X = Opens.grothendieckTopology X ↔
      ∀ U : Opens X, IsCompact (U : Set X) := by
  classical
  constructor
  · intro heq U
    apply isCompact_of_finite_subcover
    intro I V ho hc
    let S : Sieve U :=
      { arrows := fun W _ => ∃ i, (W : Set X) ⊆ V i
        downward_closed := fun ⟨i, hi⟩ g => ⟨i, fun _ hx => hi (g.le hx)⟩ }
    have hS : S ∈ Opens.grothendieckTopology X U := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
      let W : Opens X := ⟨(U : Set X) ∩ V i, U.isOpen.inter (ho i)⟩
      have hW : W ≤ U := fun _ hy => hy.1
      exact ⟨W, homOfLE hW, ⟨i, fun _ hy => hy.2⟩, hx, hi⟩
    rw [← heq] at hS
    obtain ⟨F, hF, hcov⟩ := mem_finite.mp hS
    have hsub (W : {W // W ∈ F}) : ∃ i, (W.1 : Set X) ⊆ V i := by
      obtain ⟨_, h⟩ := hF W.1 W.2
      exact h
    choose i hi using hsub
    refine ⟨F.attach.image i, ?_⟩
    intro x hx
    obtain ⟨W, hW, hxW⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨i ⟨W, hW⟩, mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hi ⟨W, hW⟩ hxW⟩⟩
  · intro hcompact
    apply le_antisymm (finite_le_local.trans local_le_usual)
    intro U S hS
    let I := {W // W ∈ domains S}
    let V (i : I) : Set X := i.1
    have hV : (U : Set X) ⊆ ⋃ i, V i := by
      intro x hx
      obtain ⟨W, f, hf, hxW⟩ := hS x hx
      exact mem_iUnion.mpr ⟨⟨W, f, hf⟩, hxW⟩
    obtain ⟨F, hF⟩ := (hcompact U).elim_finite_subcover V (fun i => i.1.isOpen) hV
    apply mem_finite.mpr
    refine ⟨F.image Subtype.val, ?_, ?_⟩
    · intro W hW
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
      exact i.2
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hF hx)
      obtain ⟨hiF, hxi⟩ := mem_iUnion.mp hi
      exact ⟨i.1, Finset.mem_image_of_mem _ hiF, hxi⟩

private theorem directed_pullback {U V : Opens X} {S : Sieve U} (hS : DirectedCover S)
    (f : V ⟶ U) : DirectedCover (S.pullback f) := by
  refine ⟨(Opens.grothendieckTopology X).pullback_stable f hS.1, ?_⟩
  intro W Q hW hQ
  obtain ⟨g, hg⟩ := hW
  obtain ⟨k, hk⟩ := hQ
  have hh := hS.2 W Q ⟨g ≫ f, hg⟩ ⟨k ≫ f, hk⟩
  have e : W ⊔ Q ⟶ V := homOfLE (sup_le g.le k.le)
  exact ⟨e, (domains_iff S (e ≫ f)).mp hh⟩

private def directedCoverage (X : Type u) [TopologicalSpace X] : Coverage (Opens X) where
  coverings U := {R | DirectedCover (Sieve.generate R)}
  pullback := by
    intro U V f R hR
    refine ⟨(Sieve.generate R).pullback f, ?_, fun _ _ hg => hg⟩
    change DirectedCover (Sieve.generate ((Sieve.generate R).pullback f).arrows)
    rw [Sieve.generate_sieve]
    exact directed_pullback hR f

/-- Adjoin all opens covered by a finite subfamily of the original sieve. -/
private def completion {U : Opens X} (S : Sieve U) : Sieve U where
  arrows V _ := FiniteSubfamily S V
  downward_closed := by
    intro V W f ⟨F, hF, hcov⟩ g
    exact ⟨F, hF, fun x hx => hcov x (g.le hx)⟩

private theorem completion_directed {U : Opens X} {S : Sieve U}
    (hS : S ∈ Opens.grothendieckTopology X U) : DirectedCover (completion S) := by
  classical
  constructor
  · intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hS x hx
    refine ⟨W, f, ⟨{W}, ?_, fun y hy => ⟨W, by simp, hy⟩⟩, hxW⟩
    intro V hV
    rw [Finset.mem_singleton.mp hV]
    exact ⟨f, hf⟩
  · intro V W hV hW
    obtain ⟨f, F, hF, hFc⟩ := hV
    obtain ⟨g, G, hG, hGc⟩ := hW
    refine ⟨homOfLE (sup_le f.le g.le), F ∪ G, ?_, ?_⟩
    · intro Q hQ
      exact (Finset.mem_union.mp hQ).elim (hF Q) (hG Q)
    · intro x hx
      rcases Opens.mem_sup.mp hx with hx | hx
      · obtain ⟨Q, hQ, hxQ⟩ := hFc x hx
        exact ⟨Q, Finset.mem_union_left _ hQ, hxQ⟩
      · obtain ⟨Q, hQ, hxQ⟩ := hGc x hx
        exact ⟨Q, Finset.mem_union_right _ hQ, hxQ⟩

private theorem ordinary_generated :
    ((finiteTopology X).toCoverage ⊔ directedCoverage X).toGrothendieck =
      Opens.grothendieckTopology X := by
  let K := (finiteTopology X).toCoverage ⊔ directedCoverage X
  change K.toGrothendieck = _
  have hK : ∀ {U : Opens X} {R : Presieve U}, R ∈ K U →
      Sieve.generate R ∈ K.toGrothendieck U :=
    fun h => Coverage.Saturate.of _ _ h
  apply le_antisymm
  · rw [Coverage.toGrothendieck_eq_sInf]
    apply sInf_le
    intro U R hR
    rcases hR with hR | hR
    · exact (finite_le_local.trans local_le_usual) U hR
    · exact hR.1
  · intro U S hS
    have hcomp : completion S ∈ K.toGrothendieck U := by
      rw [← Sieve.generate_sieve (completion S)]
      apply hK
      apply Or.inr
      change DirectedCover (Sieve.generate (completion S).arrows)
      simpa only [Sieve.generate_sieve] using completion_directed hS
    apply K.toGrothendieck.transitive hcomp S
    intro V f hf
    rw [← Sieve.generate_sieve (S.pullback f)]
    apply hK
    exact Or.inl (by
      change Sieve.generate (S.pullback f).arrows ∈ finiteTopology X V
      rw [Sieve.generate_sieve, mem_finite]
      exact finite_refine hf f)

private theorem sheaf_iff {F : (Opens X)ᵒᵖ ⥤ Type u} :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) F ↔
      Presheaf.IsSheaf (finiteTopology X) F ∧
        ∀ (U : Opens X) (S : Sieve U), DirectedCover S → Presieve.IsSheafFor F S.arrows := by
  simp only [isSheaf_iff_isSheaf_of_type]
  rw [← ordinary_generated, Presieve.isSheaf_sup, (Coverage.gi (Opens X)).l_u_eq,
    Presieve.isSheaf_coverage]
  apply and_congr_right'
  constructor
  · intro h U S hS
    exact h S.arrows (by
      change DirectedCover (Sieve.generate S.arrows)
      simpa only [Sieve.generate_sieve] using hS)
  · intro h U R hR
    exact (Presieve.isSheafFor_iff_generate _).mpr (h U (Sieve.generate R) hR)

private theorem essSurj_iff (h : finiteTopology X ≤ Opens.grothendieckTopology X) :
    (comparison X h).EssSurj ↔ ∀ U : Opens X, IsCompact (U : Set X) := by
  rw [← finite_eq_iff_compact]
  constructor
  · intro hsurj
    apply le_antisymm h
    apply le_topology_of_closedSieves_isSheaf
    let F := (Functor.closedSieves (finiteTopology X)).toFunctor
    let P : Sheaf (finiteTopology X) (Type u) :=
      ⟨F, (isSheaf_iff_isSheaf_of_type _ _).mpr (classifier_isSheaf _)⟩
    obtain ⟨Q, ⟨e⟩⟩ := hsurj.mem_essImage P
    have iso : Q.obj ≅ F := (sheafToPresheaf _ _).mapIso e
    exact (isSheaf_iff_isSheaf_of_type _ _).mp ((Presheaf.isSheaf_of_iso_iff iso).mp Q.property)
  · intro heq
    constructor
    intro P
    exact ⟨⟨P.obj, heq ▸ P.property⟩, ⟨Iso.refl P⟩⟩

private theorem compact_opens_iff_finite [T2Space X] :
    (∀ U : Opens X, IsCompact (U : Set X)) ↔ Finite X := by
  constructor
  · intro h
    have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x => by
      have hx : IsClosed ({x}ᶜ : Set X) := (h ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩).isClosed
      simpa only [compl_compl] using hx.isOpen_compl
    have : Finite ((⊤ : Opens X) : Set X) := isCompact_iff_finite.mp (h ⊤)
    exact Finite.of_injective
      (fun x : X => (⟨x, trivial⟩ : ((⊤ : Opens X) : Set X)))
      (fun _ _ hxy => congrArg Subtype.val hxy)
  · intro h
    exact fun U => (Set.toFinite (U : Set X)).isCompact

private theorem result : type_of% @OMA.S_mo_220703.main := by
  intro X _
  have h : finiteTopology X ≤ Opens.grothendieckTopology X := finite_le_local.trans local_le_usual
  refine ⟨fun _ _ => mem_finite, finite_le_local, local_le_usual, local_eq_usual,
    ?_, finite_eq_iff_compact, fun _ => sheaf_iff, h, ?_, ?_, essSurj_iff h, ?_⟩
  · intro hsc hlc ht2
    apply local_eq_usual
    intro U
    let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    infer_instance
  · change (ObjectProperty.ιOfLE (fun _ hF => hF.of_le h)).Full
    infer_instance
  · change (ObjectProperty.ιOfLE (fun _ hF => hF.of_le h)).Faithful
    infer_instance
  · intro ht2
    exact (essSurj_iff h).trans compact_opens_iff_finite

end OMA.S_mo_220703

theorem OMA.solution : type_of% @OMA.S_mo_220703.main :=
  OMA.S_mo_220703.result
