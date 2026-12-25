import OMAStatements.S_mo_365581
open CategoryTheory AlgebraicGeometry Limits Opposite OMA.S_mo_365581

namespace OMA_Helpers

lemma avoid {X : Type} [TopologicalSpace X] {K : Set (X × X)}
    (hc : IsCompact K)
    (hs : ∀ z ∈ K, ∃ A : Set X, IsClopen A ∧ z.1 ∈ A ∧ z.2 ∉ A) (x : X) :
    ∃ V : TopologicalSpace.Opens X, x ∈ V ∧ ∀ z ∈ K, z.1 ∈ V → z.2 ∉ V := by
  refine hc.induction_on (p := fun s => ∃ V : TopologicalSpace.Opens X,
    x ∈ V ∧ ∀ z ∈ s, z.1 ∈ V → z.2 ∉ V) ⟨⊤, trivial, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨V, hx, hV⟩
    exact ⟨V, hx, fun z hz => hV z (h hz)⟩
  · rintro s t ⟨V, hx, hV⟩ ⟨W, hy, hW⟩
    refine ⟨V ⊓ W, ⟨hx, hy⟩, ?_⟩
    rintro z (hz | hz) ha hb
    · exact hV z hz ha.1 hb.1
    · exact hW z hz ha.2 hb.2
  · intro z hz
    obtain ⟨A, hA, ha, hb⟩ := hs z hz
    refine ⟨A ×ˢ Aᶜ, mem_nhdsWithin_of_mem_nhds
      ((hA.isOpen.prod hA.isClosed.isOpen_compl).mem_nhds ⟨ha, hb⟩), ?_⟩
    by_cases h : x ∈ A
    · exact ⟨⟨A, hA.isOpen⟩, h, fun _ hw _ => hw.2⟩
    · exact ⟨⟨Aᶜ, hA.isClosed.isOpen_compl⟩, h, fun _ hw hu => False.elim (hu hw.1)⟩

lemma localRep (F : Sheaf Scheme.zariskiTopology.{0} (Type 0))
    {J : Type} {X : J → Scheme.{0}} (f : ∀ j, yoneda.obj (X j) ⟶ F.obj)
    (hf : ∀ j, IsOpenImmersion.presheaf (f j))
    (hc : ∀ (T : Scheme.{0}) (g : yoneda.obj T ⟶ F.obj) (t : T),
      ∃ (j : J) (S : Scheme.{0}) (a : S ⟶ X j) (b : S ⟶ T) (s : S),
        b s = t ∧ yoneda.map a ≫ f j = yoneda.map b ≫ g) :
    F.obj.IsRepresentable := by
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    constructor
    intro T u
    let g : yoneda.obj T ⟶ F.obj := yonedaEquiv.symm u
    let family := fun j => (hf j).rep.pullback g
    let p : ∀ j, family j ⟶ T := fun j => (hf j).rep.snd g
    have hm : Presieve.ofArrows family p ∈ Scheme.precoverage IsOpenImmersion T := by
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨?_, fun j => (hf j).property_snd g⟩
      intro t
      obtain ⟨j, S, a, b, s, ht, h⟩ := hc T g t
      refine ⟨j, (hf j).rep.lift' a b h s, ?_⟩
      rw [← Scheme.Hom.comp_apply, show _ ≫ p j = b from (hf j).rep.lift'_snd a b h, ht]
    refine Scheme.zariskiTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck hm)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨j⟩
    let a := (hf j).rep.fst' g
    refine ⟨(Sigma.ι (fun j => yoneda.obj (X j)) j).app _ a, ?_⟩
    have h : yoneda.map a ≫ f j = yoneda.map (p j) ≫ g := ((hf j).rep.isPullback' g).w
    rw [← NatTrans.comp_app_apply, Sigma.ι_desc]
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op (family j))) (𝟙 (family j))
    simp only [NatTrans.comp_app_apply, yoneda_map_app] at e
    exact e
  exact Scheme.LocalRepresentability.isRepresentable hf

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_365581.main := by
  intro F I U f K ho he hc hk hd hs
  choose V hx hv using fun i x => OMA_Helpers.avoid (hk i) (hs i) x
  refine OMA_Helpers.localRep F (J := Σ i, U i)
    (X := fun j => (show (U j.1).Opens from V j.1 j.2).toScheme)
    (fun j => chart (F := F) (f j.1) (V j.1 j.2)) ?_ ?_
  · rintro ⟨i, x⟩
    let W : (U i).Opens := V i x
    have hm : Mono (chart (F := F) (f i) W) := by
      refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
      intro T
      apply (CategoryTheory.mono_iff_injective _).mpr
      intro a b hab
      change T.unop ⟶ W.toScheme at a b
      apply (cancel_mono W.ι).mp
      by_contra hn
      obtain ⟨t, ht⟩ := hd i T.unop (a ≫ W.ι) (b ≫ W.ι) hab hn
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at ht
      exact hv i x _ ht (a t).property (b t).property
    refine ⟨(he i W).1, ?_⟩
    intro A B g l r h
    exact ho r ((he i W).2 g l r h) (yoneda.mono_of_mono_map (h.mono_snd_of_mono hm))
  · intro T g t
    obtain ⟨i, x, S, a, b, s, ht, h⟩ := hc V hx T g t
    exact ⟨⟨i, x⟩, S, a, b, s, ht, h⟩
