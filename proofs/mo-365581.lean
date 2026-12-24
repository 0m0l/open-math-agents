import OMAStatements.S_mo_365581

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Opposite
open AlgebraicGeometry Set

namespace OMA.P_mo_365581

lemma smallOpen {X : Scheme.{0}} {K : Set (X × X)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, ∃ A : Set X, IsClopen A ∧ z.1 ∈ A ∧ z.2 ∉ A)
    (x : X) : ∃ V : X.Opens, x ∈ V ∧ ∀ z ∈ K, ¬ (z.1 ∈ V ∧ z.2 ∈ V) := by
  classical
  have h (z : K) : ∃ A : Set X, IsClopen A ∧ z.val.1 ∈ A ∧ z.val.2 ∉ A :=
    hsep z.val z.property
  choose A hA h₁ h₂ using h
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z => A z ×ˢ (A z)ᶜ)
    (fun z => (hA z).2.prod (hA z).1.isOpen_compl)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, h₁ ⟨z, hz⟩, h₂ ⟨z, hz⟩⟩)
  let B (z : K) := if x ∈ A z then A z else (A z)ᶜ
  have hB (z : K) : IsOpen (B z) := by
    dsimp [B]
    split
    · exact (hA z).2
    · exact (hA z).1.isOpen_compl
  refine ⟨⟨⋂ z ∈ s, B z, isOpen_biInter_finset (fun z _ => hB z)⟩, ?_, ?_⟩
  · change x ∈ ⋂ z ∈ s, B z
    simp only [mem_iInter]
    intro z _
    by_cases hx : x ∈ A z <;> simp [B, hx]
  · intro z hz hzV
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hws, hwz⟩ := mem_iUnion.mp hw
    change z.1 ∈ A w ∧ z.2 ∉ A w at hwz
    change z.1 ∈ (⋂ w ∈ s, B w) ∧ z.2 ∈ (⋂ w ∈ s, B w) at hzV
    simp only [mem_iInter] at hzV
    by_cases hx : x ∈ A w
    · exact hwz.2 (by simpa [B, hx] using hzV.2 w hws)
    · exact (show z.1 ∉ A w by simpa [B, hx] using hzV.1 w hws) hwz.1

end OMA.P_mo_365581

open OMA.S_mo_365581 OMA.P_mo_365581

theorem OMA.solution : type_of% @OMA.S_mo_365581.main := by
  classical
  intro F I U f K hopen het hcover hcompact hrel hsep
  choose V hx havoid using fun i x => smallOpen (hcompact i) (hsep i) x
  let J := Σ i, U i
  let W (j : J) := (V j.1 j.2).toScheme
  let e (j : J) : yoneda.obj (W j) ⟶ F.obj := chart (F := F) (f j.1) (V j.1 j.2)
  have emono (j : J) : Mono (e j) := by
    constructor
    intro P α β h
    apply hom_ext_yoneda
    intro T γ
    obtain ⟨a, ha⟩ := yoneda.map_surjective (γ ≫ α)
    obtain ⟨b, hb⟩ := yoneda.map_surjective (γ ≫ β)
    have hmaps : yoneda.map a ≫ e j = yoneda.map b ≫ e j := by
      rw [ha, hb, assoc, assoc, h]
    let ι := (V j.1 j.2).ι
    change yoneda.map a ≫ yoneda.map ι ≫ f j.1 =
      yoneda.map b ≫ yoneda.map ι ≫ f j.1 at hmaps
    rw [← assoc, ← assoc, ← Functor.map_comp, ← Functor.map_comp] at hmaps
    have heq : (f j.1).app (op T) (a ≫ ι) = (f j.1).app (op T) (b ≫ ι) := by
      simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using
        congrArg (fun k => yonedaEquiv k) hmaps
    have hab : a ≫ ι = b ≫ ι := by
      by_contra hn
      obtain ⟨t, ht⟩ := hrel j.1 T _ _ heq hn
      apply havoid j.1 j.2 _ ht
      change (a t).val ∈ V j.1 j.2 ∧ (b t).val ∈ V j.1 j.2
      exact ⟨(a t).property, (b t).property⟩
    have : Mono ι := inferInstanceAs (Mono (V j.1 j.2).ι)
    rw [← ha, ← hb, (cancel_mono ι).mp hab]
  have eopen (j : J) : IsOpenImmersion.presheaf (e j) := by
    have hj : (show MorphismProperty Scheme from @Etale).presheaf (e j) :=
      het j.1 (V j.1 j.2)
    refine ⟨hj.rep, ?_⟩
    intro A B g p q hp
    haveI : Mono (e j) := emono j
    exact hopen q (hj.property g p q hp) (yoneda.mono_of_mono_map hp.mono_snd_of_mono)
  haveI loc : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc e) := by
    constructor
    intro T u
    let g : yoneda.obj T ⟶ F.obj := yonedaEquiv.symm u
    let rep (j : J) := (eopen j).rep
    let P (j : J) := (rep j).pullback g
    let p (j : J) : P j ⟶ T := (rep j).snd g
    have surj (t : T) : ∃ j s, p j s = t := by
      obtain ⟨i, x, S, a, b, s, hs, h⟩ := hcover V hx T g t
      let j : J := ⟨i, x⟩
      have hl : (rep j).lift' a b h ≫ p j = b := (rep j).lift'_snd a b h
      refine ⟨j, ((rep j).lift' a b h) s, ?_⟩
      rw [← Scheme.Hom.comp_apply, hl, hs]
    let cov : T.OpenCover := Scheme.Cover.mkOfCovers J P p surj
      (fun j => (eopen j).property_snd g)
    refine Scheme.zariskiTopology.superset_covering ?_ cov.mem_grothendieckTopology
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨j⟩
    change (Presheaf.imageSieve (Sigma.desc e) u) (p j)
    let a := (rep j).fst' g
    refine ⟨(Sigma.ι (fun j => yoneda.obj (W j)) j).app _ a, ?_⟩
    have hleft : (Sigma.desc e).app (op (P j))
        ((Sigma.ι (fun j => yoneda.obj (W j)) j).app (op (P j)) a) =
        (e j).app (op (P j)) a := by
      exact congrArg (fun k => k.app (op (P j)) a) (Sigma.ι_desc e j)
    rw [hleft, ← map_yonedaEquiv (e j) a, yonedaEquiv_naturality,
      ((rep j).isPullback' g).w, ← yonedaEquiv_naturality]
    simp only [g, Equiv.apply_symm_apply, p]
  exact Scheme.LocalRepresentability.isRepresentable eopen
