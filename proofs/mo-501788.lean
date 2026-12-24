import OMAStatements.S_mo_501788
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_501788
namespace OMA.T501788


/-- `S` is a rational curve in `X` with an open neighbourhood `U` that a proper map `q`
contracts to a point `y` of a normal variety `V`, `q` being an isomorphism elsewhere. -/
structure Datum {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) (S : Set X) where
  U : Scheme.{0}
  V : Scheme.{0}
  C : Scheme.{0}
  i : U ⟶ X
  q : U ⟶ V
  v : V ⟶ Spec (CommRingCat.of ℂ)
  c : C ⟶ U
  y : V
  hi : IsOpenImmersion i
  hq : IsProper q
  hsep : IsSeparated v
  hft : LocallyOfFiniteType v
  comm : q ≫ v = i ≫ π
  hV : normalIntegralVariety V
  hy : IsClosed ({y} : Set V)
  fib : q ⁻¹' {y} = Set.range c
  hC : AlgebraicGeometry.IsIntegral C
  hc : IsClosedImmersion c
  hCp : IsProper (c ≫ i ≫ π)
  hCb : Scheme.BirationalOver (c ≫ i ≫ π) (affineLineMap ℂ)
  two : Nontrivial C
  iso : ∃ O : V.Opens, (O : Set V) = {y}ᶜ ∧ IsIso (q ∣_ O)
  ne : ({y}ᶜ : Set V).Nonempty
  hS : S = Set.range (c ≫ i)

/-- The open cover of a scheme by two open immersions. -/
noncomputable def pairCover {A B X : Scheme.{0}} (j₁ : A ⟶ X) (j₂ : B ⟶ X) [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂) :
    Scheme.OpenCover.{0} X where
  I₀ := Bool
  X b := match b with
    | true => A
    | false => B
  f b := match b with
    | true => j₁
    | false => j₂
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => (h x).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩), fun b => ?_⟩
    cases b <;> assumption

theorem glue_hom {A B X Z : Scheme.{0}} (j₁ : A ⟶ X) (j₂ : B ⟶ X) [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂) (f₁ : A ⟶ Z) (f₂ : B ⟶ Z)
    (H : ∀ (T : Scheme.{0}) (a : T ⟶ A) (b : T ⟶ B), a ≫ j₁ = b ≫ j₂ → a ≫ f₁ = b ≫ f₂) :
    ∃ f : X ⟶ Z, j₁ ≫ f = f₁ ∧ j₂ ≫ f = f₂ := by
  let c := pairCover j₁ j₂ h
  let g : ∀ b, c.X b ⟶ Z := fun b => match b with
    | true => f₁
    | false => f₂
  have hg : ∀ x y, pullback.fst (c.f x) (c.f y) ≫ g x = pullback.snd _ _ ≫ g y := by
    rintro (_ | _) (_ | _)
    · have : pullback.fst j₂ j₂ = pullback.snd j₂ j₂ := (cancel_mono j₂).1 pullback.condition
      exact congrArg (· ≫ f₂) this
    · exact (H _ (pullback.snd j₂ j₁) (pullback.fst j₂ j₁) pullback.condition.symm).symm
    · exact H _ (pullback.fst j₁ j₂) (pullback.snd j₁ j₂) pullback.condition
    · have : pullback.fst j₁ j₁ = pullback.snd j₁ j₁ := (cancel_mono j₁).1 pullback.condition
      exact congrArg (· ≫ f₁) this
  exact ⟨c.glueMorphisms g hg, c.ι_glueMorphisms g hg true, c.ι_glueMorphisms g hg false⟩

theorem hom_ext_pair {A B X Z : Scheme.{0}} (j₁ : A ⟶ X) (j₂ : B ⟶ X) [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂) {f g : X ⟶ Z}
    (h₁ : j₁ ≫ f = j₁ ≫ g) (h₂ : j₂ ≫ f = j₂ ≫ g) : f = g := by
  refine (pairCover j₁ j₂ h).hom_ext _ _ ?_
  rintro (_ | _)
  · exact h₂
  · exact h₁

/-- Separatedness descends along universally closed surjections. -/
theorem sep_of_surj {X Z T : Scheme.{0}} (f : X ⟶ Z) (ζ : Z ⟶ T) [UniversallyClosed f]
    [Surjective f] [IsSeparated (f ≫ ζ)] : IsSeparated ζ := by
  let l : X ⟶ pullback (f ≫ ζ) ζ := pullback.lift (𝟙 X) f (by simp)
  have hl : l ≫ pullback.snd (f ≫ ζ) ζ = f := pullback.lift_snd _ _ _
  have h1 : UniversallyClosed l := by
    have : UniversallyClosed (l ≫ pullback.snd (f ≫ ζ) ζ) := by rw [hl]; infer_instance
    exact UniversallyClosed.of_comp_of_isSeparated l (pullback.snd (f ≫ ζ) ζ)
  let m : pullback (f ≫ ζ) ζ ⟶ pullback ζ ζ :=
    pullback.lift (pullback.fst (f ≫ ζ) ζ ≫ f) (pullback.snd (f ≫ ζ) ζ)
      (by rw [Category.assoc, pullback.condition])
  have m1 : m ≫ pullback.fst ζ ζ = pullback.fst (f ≫ ζ) ζ ≫ f := pullback.lift_fst _ _ _
  have m2 : m ≫ pullback.snd ζ ζ = pullback.snd (f ≫ ζ) ζ := pullback.lift_snd _ _ _
  have hm : UniversallyClosed m := by
    have h2 : IsPullback m (pullback.fst (f ≫ ζ) ζ) (pullback.fst ζ ζ) f := by
      refine IsPullback.of_right ?_ m1 (IsPullback.of_hasPullback ζ ζ).flip
      rw [m2]
      exact (IsPullback.of_hasPullback (f ≫ ζ) ζ).flip
    exact MorphismProperty.of_isPullback (P := @UniversallyClosed) h2.flip ‹_›
  have hl' : l ≫ pullback.fst (f ≫ ζ) ζ = 𝟙 X := pullback.lift_fst _ _ _
  have e : l ≫ m = f ≫ pullback.diagonal ζ := by
    apply pullback.hom_ext
    · rw [Category.assoc, m1, ← Category.assoc, hl', Category.assoc, pullback.diagonal_fst,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc, m2, hl, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hr : Set.range (pullback.diagonal ζ) = Set.range (l ≫ m) := by
    rw [e, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, f.surjective.range_eq,
      Set.image_univ]
  constructor
  apply IsClosedImmersion.of_isPreimmersion
  rw [hr]
  exact (l ≫ m).isClosedMap.isClosed_range

theorem proper_of_surj {X Z T : Scheme.{0}} (f : X ⟶ Z) (ζ : Z ⟶ T) [IsProper f]
    [Surjective f] [IsProper (f ≫ ζ)] [LocallyOfFiniteType ζ] : IsProper ζ := by
  have := sep_of_surj f ζ
  have := UniversallyClosed.of_comp_surjective f ζ
  constructor

/-- The pushout of two open immersions, with its points. -/
theorem pushout_open {P A B : Scheme.{0}} (a : P ⟶ A) (b : P ⟶ B) [IsOpenImmersion a]
    [IsOpenImmersion b] :
    IsOpenImmersion (pushout.inl a b) ∧ IsOpenImmersion (pushout.inr a b) ∧
    (∀ z, z ∈ Set.range (pushout.inl a b) ∨ z ∈ Set.range (pushout.inr a b)) ∧
    ∀ x y, pushout.inl a b x = pushout.inr a b y → ∃ p, a p = x ∧ b p = y := by
  refine ⟨inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left)),
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right)), ?_, ?_⟩
  · intro z
    obtain ⟨k, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) z
    rcases k with _ | _ | _
    · left
      refine ⟨a x, ?_⟩
      rw [← hx, ← colimit.w (span a b) WalkingSpan.Hom.fst]
      rfl
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩
  · intro x y hxy
    obtain ⟨k, s, t, p, hp, hq⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span a b)
      (i := WalkingSpan.left) (j := WalkingSpan.right)).1 hxy
    rcases k with _ | _ | _
    · obtain rfl : s = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      obtain rfl : t = WalkingSpan.Hom.snd := Subsingleton.elim _ _
      exact ⟨p, hp, hq⟩
    · change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at t
      cases t
    · change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at s
      cases s

theorem glue_abs {X U V : Scheme.{0}} (i : U ⟶ X) (q : U ⟶ V) [IsOpenImmersion i] (A : X.Opens)
    (O : V.Opens) (hAO : i ⁻¹ᵁ A = q ⁻¹ᵁ O) (hcov : ∀ x, x ∈ Set.range A.ι ∨ x ∈ Set.range i)
    [IsIso (q ∣_ O)] :
    ∃ (Z : Scheme.{0}) (α : A.toScheme ⟶ Z) (β : V ⟶ Z) (f : X ⟶ Z),
      IsOpenImmersion α ∧ IsOpenImmersion β ∧ A.ι ≫ f = α ∧ i ≫ f = q ≫ β ∧
      (∀ z, z ∈ Set.range α ∨ z ∈ Set.range β) ∧
      (∀ a b, α a = β b → ∃ u : U, i u = A.ι a ∧ q u = b ∧ b ∈ O) ∧
      ∀ (T : Scheme.{0}) (π : X ⟶ T) (v : V ⟶ T), i ≫ π = q ≫ v →
        ∃ ζ : Z ⟶ T, f ≫ ζ = π ∧ β ≫ ζ = v := by
  let b : (q ⁻¹ᵁ O).toScheme ⟶ V := (q ⁻¹ᵁ O).ι ≫ q
  have hb : IsOpenImmersion b := by
    have : b = q ∣_ O ≫ O.ι := (morphismRestrict_ι q O).symm
    rw [this]
    infer_instance
  have mem (u : U) : i u ∈ A ↔ q u ∈ O := by
    change u ∈ i ⁻¹ᵁ A ↔ u ∈ q ⁻¹ᵁ O
    rw [hAO]
  have hr : Set.range ((q ⁻¹ᵁ O).ι ≫ i) ⊆ Set.range A.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (mem u.1).2 u.2
  let a : (q ⁻¹ᵁ O).toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι ((q ⁻¹ᵁ O).ι ≫ i) hr
  have ha : a ≫ A.ι = (q ⁻¹ᵁ O).ι ≫ i := IsOpenImmersion.lift_fac _ _ _
  have ha' : IsOpenImmersion a := by
    have : IsOpenImmersion (a ≫ A.ι) := by rw [ha]; infer_instance
    exact IsOpenImmersion.of_comp a A.ι
  obtain ⟨hα, hβ, hs, ho⟩ := pushout_open a b
  have hw : a ≫ pushout.inl a b = (q ⁻¹ᵁ O).ι ≫ q ≫ pushout.inr a b := by
    rw [pushout.condition, Category.assoc]
  obtain ⟨f, hf₁, hf₂⟩ := glue_hom A.ι i hcov (pushout.inl a b) (q ≫ pushout.inr a b) (by
    intro T s t hst
    have ht : Set.range t ⊆ Set.range (q ⁻¹ᵁ O).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      apply (mem (t x)).1
      rw [← Scheme.Hom.comp_apply, ← hst]
      exact (s x).2
    have ht' := IsOpenImmersion.lift_fac (q ⁻¹ᵁ O).ι t ht
    generalize IsOpenImmersion.lift (q ⁻¹ᵁ O).ι t ht = t' at ht'
    have hs' : s = t' ≫ a := by
      rw [← cancel_mono A.ι, hst, Category.assoc, ha, ← ht', Category.assoc]
    rw [hs', Category.assoc, hw, ← ht', Category.assoc])
  refine ⟨pushout a b, pushout.inl a b, pushout.inr a b, f, hα, hβ, hf₁, hf₂, hs, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨p, rfl, rfl⟩ := ho x y hxy
    refine ⟨(q ⁻¹ᵁ O).ι p, ?_, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha]
    · rw [← Scheme.Hom.comp_apply]
    · exact p.2
  · intro T π v hv
    refine ⟨pushout.desc (A.ι ≫ π) v ?_, ?_, pushout.inr_desc _ _ _⟩
    · rw [← Category.assoc, ha, Category.assoc, hv, Category.assoc]
    · refine hom_ext_pair A.ι i hcov ?_ ?_
      · rw [← Category.assoc, hf₁, pushout.inl_desc]
      · rw [← Category.assoc, hf₂, Category.assoc, pushout.inr_desc, hv]

/-- Restricting to the range of an open immersion is a base change. -/
theorem restrict_of_sq (P : MorphismProperty Scheme.{0}) [P.RespectsIso] {U X V Z : Scheme.{0}}
    (i : U ⟶ X) (q : U ⟶ V) (f : X ⟶ Z) (β : V ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion β]
    (h : i ≫ f = q ≫ β) (hr : ∀ x, f x ∈ Set.range β → x ∈ Set.range i) (hq : P q) :
    P (f ∣_ β.opensRange) := by
  have hr' : f ⁻¹ᵁ β.opensRange = i.opensRange := by
    ext x
    constructor
    · exact hr x
    · rintro ⟨u, rfl⟩
      refine ⟨q u, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
  have H : IsPullback i q f β := (IsOpenImmersion.isPullback q i β f h hr').flip
  refine (P.arrow_mk_iso_iff (morphismRestrictOpensRange f β)).mpr ?_
  rw [← H.isoPullback_inv_snd]
  exact (P.cancel_left_of_respectsIso _ _).mpr hq

theorem of_pair (P : MorphismProperty Scheme.{0}) [HasRingHomProperty P RingHom.FiniteType]
    {A B X T : Scheme.{0}} (j₁ : A ⟶ X) (j₂ : B ⟶ X) [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂) (ζ : X ⟶ T)
    (h₁ : P (j₁ ≫ ζ)) (h₂ : P (j₂ ≫ ζ)) : P ζ := by
  refine IsZariskiLocalAtSource.of_openCover (pairCover j₁ j₂ h) ?_
  rintro (_ | _)
  · exact h₂
  · exact h₁

theorem stalk_iff {A Z : Scheme.{0}} (α : A ⟶ Z) [IsOpenImmersion α] (a : A) :
    (IsDomain (Z.presheaf.stalk (α a)) ∧ IsIntegrallyClosed (Z.presheaf.stalk (α a))) ↔
      (IsDomain (A.presheaf.stalk a) ∧ IsIntegrallyClosed (A.presheaf.stalk a)) := by
  let e : Z.presheaf.stalk (α a) ≃+* A.presheaf.stalk a :=
    (asIso (α.stalkMap a)).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨e.toMulEquiv.isDomain_iff.1 h₁, IsIntegrallyClosed.of_equiv e⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨e.toMulEquiv.isDomain_iff.2 h₁, IsIntegrallyClosed.of_equiv e.symm⟩

theorem normal_mk {X Z : Scheme.{0}} (f : X ⟶ Z) (hf : Function.Surjective f)
    (hX : AlgebraicGeometry.IsIntegral X)
    (h : ∀ z : Z, IsDomain (Z.presheaf.stalk z) ∧ IsIntegrallyClosed (Z.presheaf.stalk z)) :
    normalIntegralVariety Z := by
  have : AlgebraicGeometry.IsReduced Z := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro z
    have := (h z).1
    infer_instance
  have : IrreducibleSpace Z := hf.irreducibleSpace f.continuous
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced Z, h⟩

/-- Lemma G. -/
theorem glue {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) (hX : normalIntegralVariety X)
    [IsProper π] {S : Set X} (d : Datum π S) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of ℂ)) (f : X ⟶ Z),
      normalIntegralVariety Z ∧ IsProper ζ ∧ f ≫ ζ = π ∧ IsProper f ∧ birationalMorphism f ∧
      contractsFinitelyManyRationalCurves π f ∧ exceptionalLocus f = S ∧
      ∃ O : Z.Opens, f ⁻¹' (O : Set Z) = Sᶜ ∧ IsIso (f ∣_ O) := by
  obtain ⟨U, V, C, i, q, v, c, y, hi, hq, hsep, hft, comm, hV, hy, fib, hC, hc, hCp, hCb, two,
    ⟨O, hO, hiso⟩, ne, hS⟩ := d
  have hci (z : C) : (c ≫ i) z = i (c z) := Scheme.Hom.comp_apply _ _ _
  have hfib (u : U) : q u = y ↔ u ∈ Set.range c := by
    rw [← fib]
    rfl
  have hp : IsProper (c ≫ i) := by
    have : IsProper ((c ≫ i) ≫ π) := by simpa only [Category.assoc] using hCp
    exact IsProper.of_comp (c ≫ i) π
  have hm : Mono (c ≫ i) := mono_comp _ _
  have hcl : IsClosedImmersion (c ≫ i) := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hp, hm⟩
  have hSc : IsClosed S := hS ▸ (c ≫ i).isClosedMap.isClosed_range
  let A : X.Opens := ⟨Sᶜ, hSc.isOpen_compl⟩
  have hu (u : U) : i u ∈ S ↔ q u = y := by
    rw [hS, hfib]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, i.isOpenEmbedding.injective ((hci z).symm.trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, hci z⟩
  have hAO : i ⁻¹ᵁ A = q ⁻¹ᵁ O := by
    ext u
    change i u ∈ Sᶜ ↔ q u ∈ (O : Set V)
    rw [hO]
    exact not_congr (hu u)
  have hcov : ∀ x, x ∈ Set.range A.ι ∨ x ∈ Set.range i := by
    intro x
    rw [Scheme.Opens.range_ι]
    by_cases h : x ∈ S
    · right
      rw [hS] at h
      obtain ⟨z, rfl⟩ := h
      exact ⟨c z, (hci z).symm⟩
    · exact Or.inl h
  obtain ⟨Z, α, β, f, hα, hβ, hAf, hif, hcovZ, hov, hdesc⟩ := glue_abs i q A O hAO hcov
  obtain ⟨ζ, hfζ, hβζ⟩ := hdesc _ π v comm.symm
  have hif' (u : U) : f (i u) = β (q u) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hif]
  have hAf' (a : A.toScheme) : f (A.ι a) = α a := by rw [← Scheme.Hom.comp_apply, hAf]
  have hpα : ∀ x, f x ∈ Set.range α → x ∈ Set.range A.ι := by
    rintro x ⟨a, ha⟩
    rcases hcov x with h | ⟨u, rfl⟩
    · exact h
    · obtain ⟨_, _, _, h3⟩ := hov _ _ (ha.trans (hif' u))
      rw [Scheme.Opens.range_ι]
      have : u ∈ i ⁻¹ᵁ A := hAO ▸ h3
      exact this
  have hpβ : ∀ x, f x ∈ Set.range β → x ∈ Set.range i := by
    rintro x ⟨b, hb⟩
    rcases hcov x with ⟨a, rfl⟩ | h
    · obtain ⟨u, h1, _⟩ := hov a b ((hAf' a).symm.trans hb.symm)
      exact ⟨u, h1⟩
    · exact h
  have isoα : IsIso (f ∣_ α.opensRange) :=
    restrict_of_sq (MorphismProperty.isomorphisms Scheme.{0}) A.ι (𝟙 _) f α
      (by rw [hAf, Category.id_comp]) hpα (inferInstanceAs (IsIso (𝟙 A.toScheme)))
  have propβ : IsProper (f ∣_ β.opensRange) := restrict_of_sq @IsProper i q f β hif hpβ hq
  have hfp : IsProper f := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper) fun z => ?_
    rcases hcovZ z with h | h
    · exact ⟨α.opensRange, h, inferInstance⟩
    · exact ⟨β.opensRange, h, propβ⟩
  have hqs : Function.Surjective q := by
    intro w
    by_cases h : w = y
    · obtain ⟨z⟩ := hC.nonempty
      exact ⟨c z, ((hfib _).2 ⟨z, rfl⟩).trans h.symm⟩
    · have hw : w ∈ O := by
        change w ∈ (O : Set V)
        rw [hO]
        exact h
      obtain ⟨u, hu⟩ := (q ∣_ O).surjective ⟨w, hw⟩
      exact ⟨u.1, (morphismRestrict_base_coe q O u).symm.trans (congrArg Subtype.val hu)⟩
  have hfs : Function.Surjective f := by
    intro z
    rcases hcovZ z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨A.ι a, hAf' a⟩
    · obtain ⟨u, rfl⟩ := hqs b
      exact ⟨i u, hif' u⟩
  have hfs' : Surjective f := ⟨hfs⟩
  have hft' : LocallyOfFiniteType ζ := by
    refine of_pair @LocallyOfFiniteType α β hcovZ ζ ?_ (hβζ ▸ hft)
    rw [← hAf, Category.assoc, hfζ]
    infer_instance
  have hζ : IsProper ζ := by
    have : IsProper (f ≫ ζ) := by rw [hfζ]; infer_instance
    exact proper_of_surj f ζ
  have hZ : normalIntegralVariety Z := by
    refine normal_mk f hfs hX.1 fun z => ?_
    rcases hcovZ z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (stalk_iff α a).2 ((stalk_iff A.ι a).1 (hX.2 _))
    · exact (stalk_iff β b).2 (hV.2 b)
  have hexc : exceptionalLocus f = S := by
    ext x
    constructor
    · intro hx
      by_contra hxS
      refine hx ⟨α.opensRange, ⟨⟨x, hxS⟩, ?_⟩, isoα⟩
      exact (hAf' ⟨x, hxS⟩).symm
    · intro hx
      rw [hS] at hx
      obtain ⟨z, rfl⟩ := hx
      rintro ⟨W, hW, hWi⟩
      have key (t : C) : f ((c ≫ i) t) = β y := by
        rw [hci, hif', (hfib _).2 ⟨t, rfl⟩]
      rw [key] at hW
      obtain ⟨z₁, z₂, hne⟩ := two.exists_pair_ne
      have h₁ : (c ≫ i) z₁ ∈ f ⁻¹ᵁ W := by
        change f _ ∈ W
        rwa [key]
      have h₂ : (c ≫ i) z₂ ∈ f ⁻¹ᵁ W := by
        change f _ ∈ W
        rwa [key]
      have h₃ : (f ∣_ W) ⟨_, h₁⟩ = (f ∣_ W) ⟨_, h₂⟩ := by
        apply Subtype.ext
        exact (morphismRestrict_base_coe f W ⟨_, h₁⟩).trans (((key z₁).trans (key z₂).symm).trans
          (morphismRestrict_base_coe f W ⟨_, h₂⟩).symm)
      have h₄ := congrArg Subtype.val ((f ∣_ W).homeomorph.injective h₃)
      exact hne ((c ≫ i).isClosedEmbedding.injective h₄)
  refine ⟨Z, ζ, f, hZ, hζ, hfζ, hfp, ?_, ?_, hexc, α.opensRange, ?_, isoα⟩
  · have hXi := hX.1
    have hZi := hZ.1
    have hAne : (A : Set X).Nonempty := by
      obtain ⟨w, hw⟩ := ne
      obtain ⟨u, rfl⟩ := hqs w
      exact ⟨i u, fun h => hw ((hu u).1 h)⟩
    have hαne : (α.opensRange : Set Z).Nonempty := by
      obtain ⟨x, hx⟩ := hAne
      exact ⟨α ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩
    refine ⟨⟨A, A.isOpen.dense hAne, α.opensRange, α.opensRange.isOpen.dense hαne,
      α.isoOpensRange⟩, ?_⟩
    change A.ι ≫ f = α.isoOpensRange.hom ≫ α.opensRange.ι
    rw [Scheme.Hom.isoOpensRange_hom_ι, hAf]
  · refine ⟨1, fun _ => C, fun _ => c ≫ i, fun _ => ⟨hC, hcl, ?_, β y, ?_, ?_⟩, ?_⟩
    · simpa only [Category.assoc] using hCb
    · have hr : ({β y} : Set Z) = Set.range ((c ≫ i) ≫ f) := by
        ext z
        constructor
        · rintro rfl
          obtain ⟨t⟩ := hC.nonempty
          exact ⟨t, by rw [Scheme.Hom.comp_apply, hci, hif', (hfib _).2 ⟨t, rfl⟩]⟩
        · rintro ⟨t, rfl⟩
          rw [Scheme.Hom.comp_apply, hci, hif', (hfib _).2 ⟨t, rfl⟩]
          rfl
      rw [hr]
      exact ((c ≫ i) ≫ f).isClosedMap.isClosed_range
    · intro t
      rw [hci, hif', (hfib _).2 ⟨t, rfl⟩]
    · rw [hexc, hS, Set.iUnion_const]
  · ext x
    constructor
    · intro hx
      have := hpα x hx
      rwa [Scheme.Opens.range_ι] at this
    · intro hx
      exact ⟨⟨x, hx⟩, (hAf' ⟨x, hx⟩).symm⟩

theorem isIso_of_factor {U V T P : Scheme.{0}} (q : U ⟶ V) (O : V.Opens) [IsIso (q ∣_ O)]
    {a : P ⟶ U} {b : P ⟶ T} {g : T ⟶ V} (H : IsPullback a b q g) (hg : Set.range g ⊆ O) :
    IsIso b := by
  have hg' : Set.range g ⊆ Set.range O.ι := by rwa [Scheme.Opens.range_ι]
  have e := IsOpenImmersion.lift_fac O.ι g hg'
  generalize IsOpenImmersion.lift O.ι g hg' = g' at e
  subst e
  have h₁ := isPullback_morphismRestrict q O
  have hw : a ≫ q = (b ≫ g') ≫ O.ι := by rw [H.w, Category.assoc]
  have h₂ : IsPullback b (h₁.lift (b ≫ g') a hw.symm) g' (q ∣_ O) := by
    refine IsPullback.of_bot ?_ (h₁.lift_fst _ _ _).symm h₁
    rw [h₁.lift_snd]
    exact H.flip
  exact h₂.isIso_fst_of_isIso

theorem normal_open {X U : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i] (hX : normalIntegralVariety X)
    (hU : Nonempty U) : normalIntegralVariety U := by
  have := hX.1
  exact ⟨isIntegral_of_isOpenImmersion i, fun u => (stalk_iff i u).1 (hX.2 (i u))⟩

/-- Lemma T. -/
theorem transport {X X' : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    (π' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π'] (O : X.Opens) (φ : O.toScheme ⟶ X')
    [IsOpenImmersion φ] (hφ : φ ≫ π' = O.ι ≫ π) {S : Set X} (hS : S ⊆ O) (d : Datum π S) :
    Nonempty (Datum π' (φ '' (O.ι ⁻¹' S))) := by
  obtain ⟨U, V, C, i, q, v, c, y, hi, hq, hsep, hft, comm, hV, hy, fib, hC, hc, hCp, hCb, two,
    ⟨Q, hQ, hiso⟩, ne, hSc⟩ := d
  have hfib (u : U) : q u = y ↔ u ∈ Set.range c := by
    rw [← fib]
    rfl
  have hci (z : C) : (c ≫ i) z = i (c z) := Scheme.Hom.comp_apply _ _ _
  let W : V.Opens := ⟨(q '' ((i ⁻¹ᵁ O : U.Opens) : Set U)ᶜ)ᶜ,
    (q.isClosedMap _ (i ⁻¹ᵁ O).isOpen.isClosed_compl).isOpen_compl⟩
  have hyW : y ∈ W := by
    rintro ⟨u, hu, huy⟩
    obtain ⟨z, rfl⟩ := (hfib u).1 huy
    apply hu
    change i (c z) ∈ O
    apply hS
    rw [hSc]
    exact ⟨z, hci z⟩
  have hWO : ∀ u, q u ∈ W → i u ∈ O := by
    intro u hu
    by_contra h
    exact hu ⟨u, h, rfl⟩
  have hr : Set.range ((q ⁻¹ᵁ W).ι ≫ i) ⊆ Set.range O.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hWO u.1 u.2
  have hj := IsOpenImmersion.lift_fac O.ι ((q ⁻¹ᵁ W).ι ≫ i) hr
  generalize IsOpenImmersion.lift O.ι ((q ⁻¹ᵁ W).ι ≫ i) hr = j at hj
  have hjo : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ O.ι) := by rw [hj]; infer_instance
    exact IsOpenImmersion.of_comp j O.ι
  have hrc : Set.range c ⊆ Set.range (q ⁻¹ᵁ W).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change q (c z) ∈ W
    rwa [(hfib _).2 ⟨z, rfl⟩]
  have hk := IsOpenImmersion.lift_fac (q ⁻¹ᵁ W).ι c hrc
  generalize IsOpenImmersion.lift (q ⁻¹ᵁ W).ι c hrc = k at hk
  have hkc : IsClosedImmersion k := by
    have : IsClosedImmersion (k ≫ (q ⁻¹ᵁ W).ι) := by rw [hk]; exact hc
    exact IsClosedImmersion.of_comp k (q ⁻¹ᵁ W).ι
  have hkj : k ≫ j ≫ O.ι = c ≫ i := by rw [hj, ← Category.assoc, hk]
  have hbase : k ≫ (j ≫ φ) ≫ π' = c ≫ i ≫ π := by
    rw [Category.assoc, hφ, ← Category.assoc j, ← Category.assoc k, hkj, Category.assoc]
  have hkz (z : C) : (k z).1 = c z := by
    rw [← hk, Scheme.Hom.comp_apply]
    rfl
  have hVi := hV.1
  have hWne : Nonempty W.toScheme := ⟨⟨y, hyW⟩⟩
  refine ⟨{
    U := (q ⁻¹ᵁ W).toScheme
    V := W.toScheme
    C := C
    i := j ≫ φ
    q := q ∣_ W
    v := W.ι ≫ v
    c := k
    y := ⟨y, hyW⟩
    hi := inferInstance
    hq := inferInstance
    hsep := inferInstance
    hft := inferInstance
    comm := ?_
    hV := normal_open W.ι hV hWne
    hy := ?_
    fib := ?_
    hC := hC
    hc := hkc
    hCp := by rw [hbase]; exact hCp
    hCb := by rw [hbase]; exact hCb
    two := two
    iso := ⟨W.ι ⁻¹ᵁ Q, ?_, ?_⟩
    ne := ?_
    hS := ?_ }⟩
  · rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comm, Category.assoc, hφ,
      ← Category.assoc j, hj, Category.assoc]
  · have : ({⟨y, hyW⟩} : Set W.toScheme) = W.ι ⁻¹' {y} := by
      ext w
      exact Subtype.ext_iff
    rw [this]
    exact hy.preimage W.ι.continuous
  · ext u
    have h₁ : (q ∣_ W) u = ⟨y, hyW⟩ ↔ q u.1 = y := by
      rw [← morphismRestrict_base_coe q W u]
      exact Subtype.ext_iff
    refine h₁.trans ((hfib u.1).trans ?_)
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext ((hkz z).trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (hkz z).symm⟩
  · ext w
    change w.1 ∈ (Q : Set V) ↔ ¬ w = ⟨y, hyW⟩
    rw [hQ]
    exact not_congr (Subtype.ext_iff (a1 := w) (a2 := ⟨y, hyW⟩)).symm
  · have h₁ := (isPullback_morphismRestrict (q ∣_ W) (W.ι ⁻¹ᵁ Q)).flip.paste_horiz
      (isPullback_morphismRestrict q W).flip
    refine isIso_of_factor q Q h₁ ?_
    rintro _ ⟨w, rfl⟩
    exact w.2
  · have hQne : (Q : Set V).Nonempty := hQ ▸ ne
    obtain ⟨w, hwW, hwQ⟩ := nonempty_preirreducible_inter W.isOpen Q.isOpen ⟨y, hyW⟩ hQne
    rw [hQ] at hwQ
    exact ⟨⟨w, hwW⟩, fun h => hwQ (congrArg Subtype.val h)⟩
  · have hz (z : C) : O.ι (j (k z)) = i (c z) := by
      rw [← hci, ← hkj, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have hz' (z : C) : (k ≫ j ≫ φ) z = φ (j (k z)) := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    ext x
    constructor
    · rintro ⟨o, ho, rfl⟩
      change O.ι o ∈ S at ho
      rw [hSc] at ho
      obtain ⟨z, hzo⟩ := ho
      refine ⟨z, (hz' z).trans (congrArg φ ?_)⟩
      apply O.ι.isOpenEmbedding.injective
      rw [hz, ← hci, hzo]
    · rintro ⟨z, rfl⟩
      refine ⟨j (k z), ?_, (hz' z).symm⟩
      change O.ι (j (k z)) ∈ S
      rw [hz, hSc]
      exact ⟨z, hci z⟩



/-- Generic-point compatible chart. -/
def IsChart {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}}
    (η : Spec (CommRingCat.of K) ⟶ X) (A : Subalgebra R K) (d : Spec (CommRingCat.of A) ⟶ X) :
    Prop :=
  IsOpenImmersion d ∧ Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ d = η

/-- The ring of the `i`-th standard chart of the closure of the point `(ψ 0 : ... : ψ m)`. -/
def chartRing (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] {m : ℕ}
    (ψ : Fin (m + 1) → K) (i : Fin (m + 1)) : Subalgebra R K :=
  Algebra.adjoin R (Set.range fun j => ψ j / ψ i)

theorem h2_quasiCompact {K : Type} [Field K] {P : Scheme.{0}}
    (η : Spec (CommRingCat.of K) ⟶ P) : QuasiCompact η := by
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact ⟨fun U _ _ => (Set.subsingleton_of_subsingleton).isCompact⟩

theorem h2_image_reduced {S P : Scheme.{0}} (η : S ⟶ P) [IsReduced S] [QuasiCompact η] :
    IsReduced η.image := by
  have : ∀ x : η.image, _root_.IsReduced (η.image.presheaf.stalk x) := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (η.imageι x)) isOpen_univ
    have hW : IsAffineOpen (η.imageι ⁻¹ᵁ U) := hU.preimage η.imageι
    have : _root_.IsReduced Γ(η.image, η.imageι ⁻¹ᵁ U) :=
      isReduced_of_injective _ (η.toImage_app_injective ⟨U, hU⟩)
    have hS : _root_.IsReduced Γ((η.imageι ⁻¹ᵁ U).toScheme, ⊤) :=
      isReduced_of_injective (η.imageι ⁻¹ᵁ U).topIso.hom.hom
        (ConcreteCategory.bijective_of_isIso (η.imageι ⁻¹ᵁ U).topIso.hom).1
    have : IsAffine (η.imageι ⁻¹ᵁ U).toScheme := hW
    have : IsReduced (η.imageι ⁻¹ᵁ U).toScheme := isReduced_of_isAffine_isReduced _
    have h3 : _root_.IsReduced ((η.imageι ⁻¹ᵁ U).toScheme.presheaf.stalk ⟨x, hxU⟩) := by
      apply AlgebraicGeometry.isReduced_stalk_of_isReduced
    exact isReduced_of_injective ((η.imageι ⁻¹ᵁ U).stalkIso ⟨x, hxU⟩).inv.hom
      (ConcreteCategory.bijective_of_isIso ((η.imageι ⁻¹ᵁ U).stalkIso ⟨x, hxU⟩).inv).1
  exact isReduced_of_isReduced_stalk _

theorem h2_image_integral {K : Type} [Field K] {P : Scheme.{0}}
    (η : Spec (CommRingCat.of K) ⟶ P) : AlgebraicGeometry.IsIntegral η.image := by
  have := h2_quasiCompact η
  have := h2_image_reduced η
  have : IrreducibleSpace η.image := by
    rw [irreducibleSpace_def]
    have h1 : IsIrreducible (Set.range η.toImage) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of K))).image _
        η.toImage.continuous.continuousOn
    have h2 := h1.closure
    rwa [η.toImage.denseRange.closure_range] at h2
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem h2_chart {R K B : Type} [CommRing R] [Field K] [Algebra R K] [CommRing B]
    {P : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ P)
    (u : Spec (CommRingCat.of B) ⟶ P) [IsOpenImmersion u]
    (φ : B →+* K) (hu : Spec.map (CommRingCat.ofHom φ) ≫ u = η)
    (A : Subalgebra R K) (ρ : B →+* A) (hρ : Function.Surjective ρ)
    (hφ : A.val.toRingHom.comp ρ = φ) :
    ∃ d : Spec (CommRingCat.of A) ⟶ η.image, IsChart η.toImage A d ∧
      Set.range d = η.imageι ⁻¹' Set.range u := by
  have := h2_quasiCompact η
  have := h2_image_reduced η
  let V := pullback η.imageι u
  let p : V ⟶ η.image := pullback.fst η.imageι u
  let q : V ⟶ Spec (CommRingCat.of B) := pullback.snd η.imageι u
  have hV : IsReduced V := isReduced_of_isOpenImmersion p
  let e : Spec (CommRingCat.of K) ⟶ V :=
    pullback.lift η.toImage (Spec.map (CommRingCat.ofHom φ)) (by rw [η.toImage_imageι, hu])
  have hep : e ≫ p = η.toImage := pullback.lift_fst _ _ _
  have heq : e ≫ q = Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _
  have : IsDominant (e ≫ p) := by rw [hep]; infer_instance
  have : IsDominant e := IsDominant.of_comp_of_isOpenImmersion e p
  have hes : IsSchemeTheoreticallyDominant e := .of_isDominant e
  let g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom ρ)
  have hg : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ hρ
  let w : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom A.val.toRingHom)
  have hwg : w ≫ g = Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  have hw : IsDominant w := by
    constructor
    refine PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _ |>.mpr ?_
    intro x hx
    have : x = 0 := Subtype.ext hx
    rw [this]; exact zero_mem _
  have hws : IsSchemeTheoreticallyDominant w := .of_isDominant w
  have k1 : g.ker = (Spec.map (CommRingCat.ofHom φ)).ker := by
    rw [← hwg, Scheme.Hom.ker_comp, hws.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have k2 : q.ker = (Spec.map (CommRingCat.ofHom φ)).ker := by
    rw [← heq, Scheme.Hom.ker_comp, hes.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hq : IsClosedImmersion q := inferInstance
  let l := IsClosedImmersion.lift q g (k2.trans k1.symm).le
  have hl : IsIso l := IsClosedImmersion.isIso_lift q g (k2.trans k1.symm)
  have hlq : l ≫ q = g := IsClosedImmersion.lift_fac _ _ _
  refine ⟨l ≫ p, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [← cancel_mono η.imageι, η.toImage_imageι, Category.assoc, Category.assoc]
    have : p ≫ η.imageι = q ≫ u := pullback.condition
    rw [this, reassoc_of% hlq, ← Category.assoc]
    exact (congrArg (· ≫ u) hwg).trans hu
  · have h1 : Set.range (l ≫ p) = Set.range p := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.range_eq_univ.mpr l.surjective, Set.image_univ]
    rw [h1]
    exact IsOpenImmersion.range_pullbackFst _ _

theorem h2_awayLift {A K : Type} [CommRing A] [Field K] (e : A →+* K) (f : A) (h : e f ≠ 0)
    (hu : IsUnit (e f)) (a : A) (n : ℕ) :
    Localization.awayLift e f hu (Localization.mk a ⟨f ^ n, n, rfl⟩) = e a / e f ^ n := by
  rw [Localization.awayLift_mk e f a (e f)⁻¹ (mul_inv_cancel₀ h) n, inv_pow, div_eq_mul_inv]

/-- Evaluation of degree-zero fractions. -/
noncomputable def h2_pt {A σ K : Type} [CommRing A] [Field K] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (e : A →+* K) (f : A)
    (h : e f ≠ 0) : HomogeneousLocalization.Away 𝒜 f →+* K :=
  (Localization.awayLift e f (IsUnit.mk0 _ h)).comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))

theorem h2_pt_mk {A σ K : Type} [CommRing A] [Field K] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (e : A →+* K) (f : A)
    (h : e f ≠ 0) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    h2_pt 𝒜 e f h (HomogeneousLocalization.Away.mk 𝒜 hf n a ha) = e a / e f ^ n :=
  h2_awayLift e f h (IsUnit.mk0 _ h) a n

theorem h2_pt_awayMap {A σ K : Type} [CommRing A] [Field K] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (e : A →+* K) (f g x : A)
    (h : e f ≠ 0) (hg0 : e g ≠ 0) (hx0 : e x ≠ 0) {d d' : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d')
    (hx : x = f * g) :
    (h2_pt 𝒜 e x hx0).comp (HomogeneousLocalization.awayMap 𝒜 hg hx) = h2_pt 𝒜 e f h := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf z
  rw [RingHom.comp_apply, HomogeneousLocalization.awayMap_mk, h2_pt_mk, h2_pt_mk, hx, map_mul,
    map_mul, map_pow, mul_pow]
  field_simp

theorem h2_pt_zero {A σ K : Type} [CommRing A] [Field K] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (e : A →+* K) (f : A)
    (h : e f ≠ 0) (a : 𝒜 0) :
    h2_pt 𝒜 e f h (HomogeneousLocalization.fromZeroRingHom 𝒜 _ a) = e a := by
  have h0 := h2_awayLift e f h (IsUnit.mk0 _ h) (a : A) 0
  have h1 : (⟨f ^ 0, 0, rfl⟩ : Submonoid.powers f) = 1 := Subtype.ext (pow_zero f)
  rw [h1, pow_zero, div_one] at h0
  exact h0

theorem h2_awayι {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {d d' : ℕ} (hdd : d = d')
    (hf : f ∈ 𝒜 d) (hf' : f ∈ 𝒜 d') (hd : 0 < d) (hd' : 0 < d') :
    Proj.awayι 𝒜 f hf hd = Proj.awayι 𝒜 f hf' hd' := by
  subst hdd
  rfl

theorem h2_compat {A σ K : Type} [CommRing A] [Field K] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (e : A →+* K) (f g : A)
    (h : e f ≠ 0) (hg0 : e g ≠ 0) {d d' : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d')
    (hd : 0 < d) (hd' : 0 < d') :
    Spec.map (CommRingCat.ofHom (h2_pt 𝒜 e f h)) ≫ Proj.awayι 𝒜 f hf hd =
      Spec.map (CommRingCat.ofHom (h2_pt 𝒜 e g hg0)) ≫ Proj.awayι 𝒜 g hg hd' := by
  have hx0 : e (f * g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h hg0
  rw [← h2_pt_awayMap 𝒜 e f g (f * g) h hg0 hx0 hf hg rfl,
    ← h2_pt_awayMap 𝒜 e g f (f * g) hg0 h hx0 hg hf (mul_comm f g),
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  exact congrArg _ (h2_awayι 𝒜 _ (add_comm d d') _ _ _ _)

theorem h2_homog {R K : Type} [CommRing R] [Field K] [Algebra R K] {m : ℕ}
    (ψ : Fin (m + 1) → K) (hψ : ∀ i, ψ i ≠ 0) (i : Fin (m + 1)) (n : ℕ)
    (a : MvPolynomial (Fin (m + 1)) R) (ha : a.IsHomogeneous n) :
    MvPolynomial.aeval ψ a / ψ i ^ n = MvPolynomial.aeval (fun j => ψ j / ψ i) a := by
  rw [div_eq_iff (pow_ne_zero _ (hψ i)), MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ j, d j = n := by
    have := ha (MvPolynomial.mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_assoc, ← h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← mul_pow, div_mul_cancel₀ _ (hψ i)]

theorem h2_finite {R : Type} [CommRing R] {m : ℕ}
    [GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)] :
    Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R 0)
      (Set.range (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R)) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem h2_kappa {R : Type} [CommRing R] {m : ℕ}
    [GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)]
    (κ : R →+* MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R 0)
    (hκ : ∀ c, (κ c : MvPolynomial (Fin (m + 1)) R) = MvPolynomial.C c) :
    Function.Bijective κ := by
  constructor
  · intro a b h
    apply MvPolynomial.C_injective (Fin (m + 1)) R
    rw [← hκ, ← hκ, h]
  · rintro ⟨p, hp⟩
    have h1 : p.totalDegree = 0 :=
    Nat.le_zero.mp (MvPolynomial.IsHomogeneous.totalDegree_le hp)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h1
    exact ⟨_, Subtype.ext ((hκ _).trans h1.symm)⟩

theorem h2_core {R K : Type} [CommRing R] [Field K] [Algebra R K] {m : ℕ}
    (ψ : Fin (m + 1) → K) (hψ : ∀ i, ψ i ≠ 0)
    [GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)]
    (κ : R →+* MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R 0)
    (hκ : ∀ c, (κ c : MvPolynomial (Fin (m + 1)) R) = MvPolynomial.C c) :
    ∃ (X : Scheme.{0}) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
      (η : Spec (CommRingCat.of K) ⟶ X)
      (d : (i : Fin (m + 1)) → Spec (CommRingCat.of (chartRing R ψ i)) ⟶ X),
      AlgebraicGeometry.IsIntegral X ∧ IsClosedImmersion j ∧
      IsProper (j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) ≫
        Spec.map (CommRingCat.ofHom κ)) ∧ IsDominant η ∧
      η ≫ j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) ≫
        Spec.map (CommRingCat.ofHom κ) = Spec.map (CommRingCat.ofHom (algebraMap R K)) ∧
      (∀ i, IsChart η (chartRing R ψ i) (d i)) ∧
      (∀ x : X, ∃ i, x ∈ Set.range (d i)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R
  let e : MvPolynomial (Fin (m + 1)) R →+* K := (MvPolynomial.aeval ψ).toRingHom
  have heX : ∀ i, e (MvPolynomial.X i) = ψ i := fun i => MvPolynomial.aeval_X ψ i
  have he : ∀ i, e (MvPolynomial.X i) ≠ 0 := fun i => by rw [heX]; exact hψ i
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) R) ∈ 𝒜 1 :=
    fun i => MvPolynomial.isHomogeneous_X R i
  let pt := fun i => h2_pt 𝒜 e (MvPolynomial.X i) (he i)
  let u := fun i => Proj.awayι 𝒜 (MvPolynomial.X i) (hX i) one_pos
  let η0 : Spec (CommRingCat.of K) ⟶ Proj 𝒜 := Spec.map (CommRingCat.ofHom (pt 0)) ≫ u 0
  have hu : ∀ i, Spec.map (CommRingCat.ofHom (pt i)) ≫ u i = η0 :=
    fun i => h2_compat 𝒜 e _ _ (he i) (he 0) (hX i) (hX 0) one_pos one_pos
  have mem : ∀ i z, pt i z ∈ chartRing R ψ i := by
    intro i z
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (hX i) z
    have h1 : pt i (HomogeneousLocalization.Away.mk 𝒜 (hX i) n a ha) =
        e a / e (MvPolynomial.X i) ^ n := h2_pt_mk 𝒜 e _ (he i) (hX i) n a ha
    have ha' : a.IsHomogeneous n := by simpa [𝒜] using ha
    rw [h1, heX]
    have h2 := h2_homog ψ hψ i n a ha'
    change MvPolynomial.aeval ψ a / ψ i ^ n ∈ _
    rw [h2, chartRing, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a, rfl⟩
  let ρ := fun i => (pt i).codRestrict (chartRing R ψ i) (mem i)
  have hρ : ∀ i, Function.Surjective (ρ i) := by
    rintro i ⟨x, hx⟩
    suffices h : ∃ z, pt i z = x by
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext hz⟩
    unfold chartRing at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨HomogeneousLocalization.Away.mk 𝒜 (hX i) 1 (MvPolynomial.X j) (hX j), ?_⟩
      refine (h2_pt_mk 𝒜 e _ (he i) (hX i) 1 _ (hX j)).trans ?_
      rw [heX, heX, pow_one]
    | algebraMap r =>
      refine ⟨HomogeneousLocalization.fromZeroRingHom 𝒜 _ (κ r), ?_⟩
      refine (h2_pt_zero 𝒜 e _ (he i) (κ r)).trans ?_
      rw [hκ]
      exact MvPolynomial.aeval_C ψ r
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  choose d hd hr using fun i =>
    h2_chart η0 (u i) (pt i) (hu i) (chartRing R ψ i) (ρ i) (hρ i) (RingHom.ext fun _ => rfl)
  have hfin : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (m + 1)) R) := by
    classical
    exact ⟨⟨Finset.univ.image MvPolynomial.X, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact h2_finite⟩⟩
  have hiso : IsIso (CommRingCat.ofHom κ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h2_kappa κ hκ)
  have hq := h2_quasiCompact η0
  refine ⟨η0.image, η0.imageι, η0.toImage, d, h2_image_integral η0, inferInstance,
    ?_, inferInstance, ?_, hd, ?_⟩
  · have : IsProper (Proj.toSpecZero 𝒜) := inferInstance
    infer_instance
  · rw [η0.toImage_imageι_assoc]
    change (Spec.map (CommRingCat.ofHom (pt 0)) ≫ u 0) ≫ Proj.toSpecZero 𝒜 ≫ _ = _
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    refine (h2_pt_zero 𝒜 e _ (he 0) (κ r)).trans ?_
    rw [hκ]
    exact MvPolynomial.aeval_C ψ r
  · intro x
    have h1 := Proj.iSup_basicOpen_eq_top' 𝒜 (MvPolynomial.X : Fin (m + 1) → _)
      (fun i => ⟨1, hX i⟩) h2_finite
    have h2 : η0.imageι x ∈ ⨆ i, Proj.basicOpen 𝒜 (MvPolynomial.X i) := by rw [h1]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
    refine ⟨i, ?_⟩
    rw [hr]
    rw [← Proj.opensRange_awayι 𝒜 _ (hX i) one_pos] at hi
    exact hi

/-- Lemma M: the closure of a `K`-point in projective space over `R`. -/
theorem model {R K : Type} [CommRing R] [Field K] [Algebra R K] {m : ℕ}
    (hR : Function.Injective (algebraMap R K))
    (ψ : Fin (m + 1) → K) (hψ : ∀ i, ψ i ≠ 0) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of R)) (η : Spec (CommRingCat.of K) ⟶ X)
      (d : (i : Fin (m + 1)) → Spec (CommRingCat.of (chartRing R ψ i)) ⟶ X),
      AlgebraicGeometry.IsIntegral X ∧ IsProper π ∧ IsDominant η ∧
      η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R K)) ∧
      (∀ i, IsChart η (chartRing R ψ i) (d i)) ∧
      (∀ x : X, ∃ i, x ∈ Set.range (d i)) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) :=
    MvPolynomial.gradedAlgebra
  let κ : R →+* MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R 0 :=
    { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (m + 1)) c⟩
      map_one' := Subtype.ext MvPolynomial.C_1
      map_mul' := fun _ _ => Subtype.ext (map_mul MvPolynomial.C _ _)
      map_zero' := Subtype.ext MvPolynomial.C_0
      map_add' := fun _ _ => Subtype.ext (map_add MvPolynomial.C _ _) }
  obtain ⟨X, j, η, d, h1, _, h3, h4, h5, h6, h7⟩ := h2_core ψ hψ κ fun _ => rfl
  exact ⟨X, _, η, d, h1, h3, h4, h5, h6, h7⟩

theorem model_projective {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
    (ψ : Fin (m + 1) → K) (hψ : ∀ i, ψ i ≠ 0) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ)) (η : Spec (CommRingCat.of K) ⟶ X)
      (d : (i : Fin (m + 1)) → Spec (CommRingCat.of (chartRing ℂ ψ i)) ⟶ X),
      AlgebraicGeometry.IsIntegral X ∧ IsProper π ∧ projectiveOver π ∧ IsDominant η ∧
      η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ∧
      (∀ i, IsChart η (chartRing ℂ ψ i) (d i)) ∧
      (∀ x : X, ∃ i, x ∈ Set.range (d i)) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  obtain ⟨X, j, η, d, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h2_core ψ hψ (constantPolynomial ℂ m) fun _ => rfl
  exact ⟨X, _, η, d, h1, h3, ⟨m, j, h2, rfl⟩, h4, h5, h6, h7⟩



section PartialMap

variable {X Y S T Z : Scheme.{0}} {ι : Type} (V : ι → Scheme.{0})

/-- The factorization of a chart through the union of the charts. -/
noncomputable def chartLift (d : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (d i)] (i : ι) :
    V i ⟶ (⨆ i, (d i).opensRange).toScheme :=
  IsOpenImmersion.lift (⨆ i, (d i).opensRange).ι (d i) (by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun i => (d i).opensRange) i)

theorem chartLift_ι (d : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (d i)] (i : ι) :
    chartLift V d i ≫ (⨆ i, (d i).opensRange).ι = d i :=
  IsOpenImmersion.lift_fac _ _ _

instance chartLift_open (d : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (d i)] (i : ι) :
    IsOpenImmersion (chartLift V d i) := by
  have : IsOpenImmersion (chartLift V d i ≫ (⨆ i, (d i).opensRange).ι) := by
    rw [chartLift_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (⨆ i, (d i).opensRange).ι

theorem chartLift_covers (d : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (d i)]
    (x : (⨆ i, (d i).opensRange).toScheme) : ∃ i v, chartLift V d i v = x := by
  obtain ⟨i, v, hv⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
  refine ⟨i, v, (⨆ i, (d i).opensRange).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, chartLift_ι]
  exact hv

/-- The open cover of the union of the charts by the charts. -/
noncomputable def chartCover (d : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (d i)] :
    (⨆ i, (d i).opensRange).toScheme.OpenCover where
  I₀ := ι
  X := V
  f := chartLift V d
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨chartLift_covers V d, inferInstance⟩

theorem chart_ext (d : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (d i)]
    {f g : (⨆ i, (d i).opensRange).toScheme ⟶ Z}
    (h : ∀ i, chartLift V d i ≫ f = chartLift V d i ≫ g) : f = g :=
  (chartCover V d).hom_ext _ _ h

theorem glueMaps (πX : X ⟶ S) (πY : Y ⟶ S) [IsSeparated πX]
    (ηX : T ⟶ X) (ηY : T ⟶ Y) [∀ i, IsReduced (V i)]
    (e : ∀ i, T ⟶ V i) (dX : ∀ i, V i ⟶ X) (dY : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (dY i)] [∀ i, IsDominant (e i)]
    (hX : ∀ i, e i ≫ dX i = ηX) (hY : ∀ i, e i ≫ dY i = ηY)
    (hπ : ∀ i, dX i ≫ πX = dY i ≫ πY) :
    ∃ φ : (⨆ i, (dY i).opensRange).toScheme ⟶ X,
      φ ≫ πX = (⨆ i, (dY i).opensRange).ι ≫ πY ∧
      ∀ i, chartLift V dY i ≫ φ = dX i := by
  have hP : ∀ i j, pullback.fst (dY i) (dY j) ≫ dX i = pullback.snd (dY i) (dY j) ≫ dX j := by
    intro i j
    have : IsReduced (pullback (dY i) (dY j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (dY i) (dY j))
    let t : T ⟶ pullback (dY i) (dY j) := pullback.lift (e i) (e j) (by rw [hY, hY])
    have h1 : IsDominant (t ≫ pullback.fst (dY i) (dY j)) := by
      rw [pullback.lift_fst]; infer_instance
    have h2 : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t (pullback.fst (dY i) (dY j))
    refine ext_of_isDominant_of_isSeparated πX ?_ t ?_
    · rw [Category.assoc, Category.assoc, hπ, hπ, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hX, hX]
  have hc : ∀ i j, pullback.fst (chartLift V dY i) (chartLift V dY j) ≫ dX i =
      pullback.snd (chartLift V dY i) (chartLift V dY j) ≫ dX j := by
    intro i j
    have h : pullback.fst (chartLift V dY i) (chartLift V dY j) ≫ dY i =
        pullback.snd (chartLift V dY i) (chartLift V dY j) ≫ dY j := by
      rw [← chartLift_ι V dY i, ← chartLift_ι V dY j, pullback.condition_assoc]
    rw [← pullback.lift_fst _ _ h, Category.assoc, hP, pullback.lift_snd_assoc]
  refine ⟨(chartCover V dY).glueMorphisms dX hc, ?_, ?_⟩
  · refine chart_ext V dY fun i => ?_
    have h := (chartCover V dY).ι_glueMorphisms dX hc i
    change chartLift V dY i ≫ _ = dX i at h
    rw [← Category.assoc, h, hπ, ← Category.assoc, chartLift_ι]
  · exact fun i => (chartCover V dY).ι_glueMorphisms dX hc i

theorem birGlue (πX : X ⟶ S) (πY : Y ⟶ S) [IsSeparated πX] [IsSeparated πY]
    (ηX : T ⟶ X) (ηY : T ⟶ Y) [∀ i, IsReduced (V i)]
    (e : ∀ i, T ⟶ V i) (dX : ∀ i, V i ⟶ X) (dY : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (dX i)] [∀ i, IsOpenImmersion (dY i)] [∀ i, IsDominant (e i)]
    (hX : ∀ i, e i ≫ dX i = ηX) (hY : ∀ i, e i ≫ dY i = ηY)
    (hπ : ∀ i, dX i ≫ πX = dY i ≫ πY) :
    ∃ φ : (⨆ i, (dY i).opensRange).toScheme ⟶ X, IsOpenImmersion φ ∧
      φ ≫ πX = (⨆ i, (dY i).opensRange).ι ≫ πY ∧
      ∀ i, chartLift V dY i ≫ φ = dX i := by
  obtain ⟨φ, hφ, hφl⟩ := glueMaps V πX πY ηX ηY e dX dY hX hY hπ
  obtain ⟨ψ, hψ, hψl⟩ := glueMaps V πY πX ηY ηX e dY dX hY hX (fun i => (hπ i).symm)
  have rφ : Set.range φ ⊆ Set.range (⨆ i, (dX i).opensRange).ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, v, rfl⟩ := chartLift_covers V dY x
    exact ⟨chartLift V dX i v, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hφl, chartLift_ι]⟩
  have rψ : Set.range ψ ⊆ Set.range (⨆ i, (dY i).opensRange).ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, v, rfl⟩ := chartLift_covers V dX x
    exact ⟨chartLift V dY i v, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hψl, chartLift_ι]⟩
  let φ' := IsOpenImmersion.lift (⨆ i, (dX i).opensRange).ι φ rφ
  let ψ' := IsOpenImmersion.lift (⨆ i, (dY i).opensRange).ι ψ rψ
  have hφ' : φ' ≫ (⨆ i, (dX i).opensRange).ι = φ := IsOpenImmersion.lift_fac _ _ _
  have hψ' : ψ' ≫ (⨆ i, (dY i).opensRange).ι = ψ := IsOpenImmersion.lift_fac _ _ _
  have l1 : ∀ i, chartLift V dY i ≫ φ' = chartLift V dX i := fun i => by
    rw [← cancel_mono (⨆ i, (dX i).opensRange).ι, Category.assoc, hφ', hφl, chartLift_ι]
  have l2 : ∀ i, chartLift V dX i ≫ ψ' = chartLift V dY i := fun i => by
    rw [← cancel_mono (⨆ i, (dY i).opensRange).ι, Category.assoc, hψ', hψl, chartLift_ι]
  have i1 : φ' ≫ ψ' = 𝟙 _ := chart_ext V dY fun i => by
    rw [← Category.assoc, l1, l2, Category.comp_id]
  have i2 : ψ' ≫ φ' = 𝟙 _ := chart_ext V dX fun i => by
    rw [← Category.assoc, l2, l1, Category.comp_id]
  have : IsIso φ' := ⟨ψ', i1, i2⟩
  refine ⟨φ, ?_, hφ, hφl⟩
  rw [← hφ']
  infer_instance

end PartialMap

theorem isDominant_spec_of_injective {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
  refine ⟨?_⟩
  have h : DenseRange (PrimeSpectrum.comap f) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot f).mp hf]
    exact bot_le
  exact h


/-- Lemma Q: glue a birational map along matching charts. -/
theorem partialMap {K : Type} [Field K] [Algebra ℂ K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (πX : X ⟶ Spec (CommRingCat.of ℂ)) (πY : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsSeparated πX] [IsSeparated πY]
    (ηX : Spec (CommRingCat.of K) ⟶ X) (ηY : Spec (CommRingCat.of K) ⟶ Y)
    (hX : ηX ≫ πX = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (hY : ηY ≫ πY = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (θ : K ≃ₐ[ℂ] K) {ι : Type} (A B : ι → Subalgebra ℂ K)
    (hAB : ∀ i, B i = (A i).map θ.toAlgHom)
    (hf : ∀ i, IsFractionRing (A i) K)
    (dX : (i : ι) → Spec (CommRingCat.of (A i)) ⟶ X) (dY : (i : ι) → Spec (CommRingCat.of (B i)) ⟶ Y)
    (hdX : ∀ i, IsChart ηX (A i) (dX i)) (hdY : ∀ i, IsChart ηY (B i) (dY i)) :
    ∃ (O : Y.Opens) (φ : O.toScheme ⟶ X), IsOpenImmersion φ ∧ φ ≫ πX = O.ι ≫ πY ∧
      (O : Set Y) = ⋃ i, Set.range (dY i) ∧
      ∀ i (P : Spec (CommRingCat.of (B i))) (P' : Spec (CommRingCat.of (A i))) (o : O),
        O.ι o = dY i P →
        (∀ a : A i, a ∈ P'.asIdeal ↔ (⟨θ a, by rw [hAB]; exact ⟨a, a.2, rfl⟩⟩ : B i) ∈ P.asIdeal) →
        φ o = dX i P' := by
  have hmem : ∀ i (a : A i), θ a ∈ B i := fun i a => by rw [hAB]; exact ⟨a, a.2, rfl⟩
  let t : ∀ i, A i →+* B i := fun i =>
    { toFun := fun a => ⟨θ a, hmem i a⟩
      map_one' := Subtype.ext (map_one θ)
      map_mul' := fun a b => Subtype.ext (map_mul θ (a : K) b)
      map_zero' := Subtype.ext (map_zero θ)
      map_add' := fun a b => Subtype.ext (map_add θ (a : K) b) }
  have ht : ∀ i, Function.Bijective (t i) := by
    refine fun i => ⟨fun a b h => Subtype.ext (θ.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨b, hb⟩
    have hb' := hb
    rw [hAB] at hb'
    obtain ⟨a, ha, rfl⟩ := hb'
    exact ⟨⟨a, ha⟩, rfl⟩
  have hti : ∀ i, IsIso (CommRingCat.ofHom (t i)) := fun i =>
    (RingEquiv.ofBijective (t i) (ht i)).toCommRingCatIso.isIso_hom
  have hoX := fun i => (hdX i).1
  have hoY := fun i => (hdY i).1
  let e : ∀ i, Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (B i)) := fun i =>
    Spec.map (CommRingCat.ofHom (B i).val.toRingHom)
  have he : ∀ i, IsDominant (e i) := fun i =>
    isDominant_spec_of_injective _ Subtype.val_injective
  let d' : ∀ i, Spec (CommRingCat.of (B i)) ⟶ X := fun i =>
    Spec.map (CommRingCat.ofHom (t i)) ≫ dX i
  have hd' : ∀ i, IsOpenImmersion (d' i) := fun i => inferInstance
  let ηX' : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom θ.toAlgHom.toRingHom) ≫ ηX
  have hX' : ∀ i, e i ≫ d' i = ηX' := by
    intro i
    change Spec.map _ ≫ Spec.map _ ≫ dX i = Spec.map _ ≫ ηX
    rw [← (hdX i).2, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hηX' : ηX' ≫ πX = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
    change (Spec.map _ ≫ ηX) ≫ πX = _
    rw [Category.assoc, hX, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact θ.toAlgHom.comp_algebraMap
  have hπ : ∀ i, d' i ≫ πX = dY i ≫ πY := by
    intro i
    refine ext_of_isDominant (e i) ?_
    rw [← Category.assoc, hX', hηX', ← Category.assoc, (hdY i).2, hY]
  obtain ⟨φ, h1, h2, h3⟩ := birGlue (fun i => Spec (CommRingCat.of (B i))) πX πY ηX' ηY e d' dY
    hX' (fun i => (hdY i).2) hπ
  refine ⟨⨆ i, (dY i).opensRange, φ, h1, h2, ?_, ?_⟩
  · rw [TopologicalSpace.Opens.coe_iSup]; rfl
  · intro i P P' o ho hP
    have ho' : o = chartLift (fun i => Spec (CommRingCat.of (B i))) dY i P := by
      refine (⨆ i, (dY i).opensRange).ι.isOpenEmbedding.injective ?_
      rw [ho, ← Scheme.Hom.comp_apply, chartLift_ι]
    rw [ho', ← Scheme.Hom.comp_apply, h3, Scheme.Hom.comp_apply]
    congr 1
    refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
    exact (hP a).symm


/-- The function field `ℂ(q, p, a)`. -/
abbrev KK : Type := FractionRing (MvPolynomial (Fin 3) ℂ)
noncomputable def qK : KK := algebraMap (MvPolynomial (Fin 3) ℂ) KK (MvPolynomial.X 0)
noncomputable def pK : KK := algebraMap (MvPolynomial (Fin 3) ℂ) KK (MvPolynomial.X 1)
noncomputable def aK : KK := algebraMap (MvPolynomial (Fin 3) ℂ) KK (MvPolynomial.X 2)

theorem KK_basis : IsTranscendenceBasis ℂ
    (algebraMap (MvPolynomial (Fin 3) ℂ) KK ∘ MvPolynomial.X) := by
  have : Algebra.IsAlgebraic (MvPolynomial (Fin 3) ℂ) KK :=
    IsLocalization.isAlgebraic KK (nonZeroDivisors (MvPolynomial (Fin 3) ℂ))
  exact (IsTranscendenceBasis.mvPolynomial (Fin 3) ℂ).algebraMap_comp

theorem KK_top (F : IntermediateField ℂ KK) (hq : qK ∈ F) (hp : pK ∈ F) (ha : aK ∈ F) (z : KK) :
    z ∈ F := by
  have h : ∀ m : MvPolynomial (Fin 3) ℂ, algebraMap _ KK m ∈ F := by
    intro m
    induction m using MvPolynomial.induction_on with
    | C c =>
      change algebraMap (MvPolynomial (Fin 3) ℂ) KK (algebraMap ℂ _ c) ∈ F
      rw [← IsScalarTower.algebraMap_apply]
      exact F.algebraMap_mem c
    | add x y hx hy => rw [map_add]; exact F.add_mem hx hy
    | mul_X x i hx =>
      rw [map_mul]
      refine F.mul_mem hx ?_
      fin_cases i
      exacts [hq, hp, ha]
  obtain ⟨n, d, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 3) ℂ) z
  exact F.div_mem (h n) (h d)

theorem frac_of (A : Subalgebra ℂ KK) (hq : qK ∈ IntermediateField.adjoin ℂ (A : Set KK))
    (hp : pK ∈ IntermediateField.adjoin ℂ (A : Set KK))
    (ha : aK ∈ IntermediateField.adjoin ℂ (A : Set KK)) : IsFractionRing A KK :=
  IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, hx, y, hy, e⟩ := IntermediateField.mem_adjoin_iff_div.mp (KK_top _ hq hp ha z)
    rw [Algebra.adjoin_eq] at hx hy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, e⟩

theorem indep_of_frac (x : Fin 3 → KK)
    (h : IsFractionRing (Algebra.adjoin ℂ (Set.range x)) KK) : AlgebraicIndependent ℂ x := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) KK :=
    IsLocalization.isAlgebraic KK (nonZeroDivisors (Algebra.adjoin ℂ (Set.range x)))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ x KK_basis.cardinalMk_eq_trdeg.le).1

theorem closed_of_frac (x : Fin 3 → KK)
    (h : IsFractionRing (Algebra.adjoin ℂ (Set.range x)) KK) :
    IsIntegrallyClosed (Algebra.adjoin ℂ (Set.range x)) :=
  .of_equiv (indep_of_frac x h).aevalEquiv.toRingEquiv

theorem range3 {α : Type} (x y z : α) : Set.range ![x, y, z] = {x, y, z} := by
  ext w; simp [eq_comm]; tauto

/-- The endomorphism of `ℂ(q, p, a)` with the given values. -/
noncomputable def endo (x : Fin 3 → KK) (hx : AlgebraicIndependent ℂ x) : KK →ₐ[ℂ] KK :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval x)
    (show Function.Injective (MvPolynomial.aeval (R := ℂ) x) from hx)

theorem endo_X (x : Fin 3 → KK) (hx : AlgebraicIndependent ℂ x) (i : Fin 3) :
    endo x hx (algebraMap (MvPolynomial (Fin 3) ℂ) KK (MvPolynomial.X i)) = x i := by
  rw [endo, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X x i

theorem KK_ext {f g : KK →ₐ[ℂ] KK} (hq : f qK = g qK) (hp : f pK = g pK) (ha : f aK = g aK) :
    f = g := by
  refine IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial (Fin 3) ℂ)) ?_
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  exacts [hq, hp, ha]

theorem endo_involutive (x : Fin 3 → KK) (hx : AlgebraicIndependent ℂ x)
    (h0 : endo x hx (x 0) = qK) (h1 : endo x hx (x 1) = pK) (h2 : endo x hx (x 2) = aK) :
    (endo x hx).comp (endo x hx) = AlgHom.id ℂ KK := by
  refine KK_ext ?_ ?_ ?_
  · rw [AlgHom.comp_apply, qK, endo_X, h0]; rfl
  · rw [AlgHom.comp_apply, pK, endo_X, h1]; rfl
  · rw [AlgHom.comp_apply, aK, endo_X, h2]; rfl

theorem poly_ne {m : MvPolynomial (Fin 3) ℂ} (c : Fin 3 → ℂ) (h : MvPolynomial.eval c m ≠ 0) :
    algebraMap (MvPolynomial (Fin 3) ℂ) KK m ≠ 0 := by
  rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  rintro rfl
  exact h (map_zero _)

theorem qK_ne : qK ≠ 0 := poly_ne 1 (by simp)
theorem pK_ne : pK ≠ 0 := poly_ne 1 (by simp)
theorem aK_ne : aK ≠ 0 := poly_ne 1 (by simp)
theorem gK_ne : pK * qK + aK ≠ 0 := by
  have h := poly_ne (m := MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 2) 1 (by simp)
  rwa [map_add, map_mul] at h

/-- The chart ring `ℂ[q, p, a]`. -/
noncomputable def A0 : Subalgebra ℂ KK := Algebra.adjoin ℂ {qK, pK, aK}
noncomputable def fK : KK := -(pK * qK ^ 2 + aK * qK)
/-- The chart ring `ℂ[1/q, f, a]`. -/
noncomputable def Ap : Subalgebra ℂ KK := Algebra.adjoin ℂ {qK⁻¹, fK, aK}

theorem fK_ne : fK ≠ 0 := by
  have h : fK = -(qK * (pK * qK + aK)) := by rw [fK]; ring
  rw [h]
  exact neg_ne_zero.mpr (mul_ne_zero qK_ne gK_ne)

theorem gen_frac (x : Fin 3 → KK) (h : ∀ F : IntermediateField ℂ KK, (∀ i, x i ∈ F) →
    qK ∈ F ∧ pK ∈ F ∧ aK ∈ F) : IsFractionRing (Algebra.adjoin ℂ (Set.range x)) KK := by
  obtain ⟨h1, h2, h3⟩ := h (IntermediateField.adjoin ℂ (Algebra.adjoin ℂ (Set.range x) : Set KK))
    fun i => IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact frac_of _ h1 h2 h3

theorem A0_frac' : IsFractionRing (Algebra.adjoin ℂ (Set.range ![qK, pK, aK])) KK :=
  gen_frac _ fun _ h => ⟨h 0, h 1, h 2⟩

theorem Ap_frac' : IsFractionRing (Algebra.adjoin ℂ (Set.range ![qK⁻¹, fK, aK])) KK :=
  gen_frac _ fun F h => by
    have hq : qK ∈ F := by
      have := F.inv_mem (h 0)
      rwa [show (![qK⁻¹, fK, aK] 0)⁻¹ = qK from inv_inv qK] at this
    have hf : fK ∈ F := h 1
    have ha : aK ∈ F := h 2
    refine ⟨hq, ?_, ha⟩
    have e : pK = -(fK + aK * qK) / qK ^ 2 := by
      have := qK_ne
      rw [fK]; field_simp; ring
    rw [e]
    exact F.div_mem (F.neg_mem (F.add_mem hf (F.mul_mem ha hq))) (pow_mem hq 2)

theorem A0_frac : IsFractionRing A0 KK := by
  have := A0_frac'; rw [range3] at this; exact this
theorem Ap_frac : IsFractionRing Ap KK := by
  have := Ap_frac'; rw [range3] at this; exact this
theorem A0_closed : IsIntegrallyClosed A0 := by
  have := closed_of_frac _ A0_frac'; rw [range3] at this; exact this
theorem Ap_closed : IsIntegrallyClosed Ap := by
  have := closed_of_frac _ Ap_frac'; rw [range3] at this; exact this

theorem PK_indep : AlgebraicIndependent ℂ ![-qK, qK ^ 2 - pK, 1 - aK] :=
  indep_of_frac _ <| gen_frac _ fun F h => by
    have hq : qK ∈ F := by
      have := F.neg_mem (h 0)
      rwa [show -(![-qK, qK ^ 2 - pK, 1 - aK] 0) = qK from neg_neg qK] at this
    have hp : qK ^ 2 - pK ∈ F := h 1
    have ha : 1 - aK ∈ F := h 2
    refine ⟨hq, ?_, ?_⟩
    · have := F.sub_mem (pow_mem hq 2) hp
      rwa [sub_sub_cancel] at this
    · have := F.sub_mem F.one_mem ha
      rwa [sub_sub_cancel] at this

theorem sK_indep : AlgebraicIndependent ℂ ![qK + aK / pK, pK, -aK] :=
  indep_of_frac _ <| gen_frac _ fun F h => by
    have hq : qK + aK / pK ∈ F := h 0
    have hp : pK ∈ F := h 1
    have ha : aK ∈ F := by
      have := F.neg_mem (h 2)
      rwa [show -(![qK + aK / pK, pK, -aK] 2) = aK from neg_neg aK] at this
    refine ⟨?_, hp, ha⟩
    have := F.sub_mem hq (F.div_mem ha hp)
    rwa [add_sub_cancel_right] at this

theorem endoP_q : endo _ PK_indep qK = -qK := endo_X _ PK_indep 0
theorem endoP_p : endo _ PK_indep pK = qK ^ 2 - pK := endo_X _ PK_indep 1
theorem endoP_a : endo _ PK_indep aK = 1 - aK := endo_X _ PK_indep 2
theorem endos_q : endo _ sK_indep qK = qK + aK / pK := endo_X _ sK_indep 0
theorem endos_p : endo _ sK_indep pK = pK := endo_X _ sK_indep 1
theorem endos_a : endo _ sK_indep aK = -aK := endo_X _ sK_indep 2

theorem endoP_comp : (endo _ PK_indep).comp (endo _ PK_indep) = AlgHom.id ℂ KK := by
  refine KK_ext ?_ ?_ ?_ <;>
    simp only [AlgHom.comp_apply, endoP_q, endoP_p, endoP_a, map_neg, map_sub, map_pow, map_one,
      AlgHom.id_apply] <;> ring

theorem endos_comp : (endo _ sK_indep).comp (endo _ sK_indep) = AlgHom.id ℂ KK := by
  refine KK_ext ?_ ?_ ?_ <;>
    simp only [AlgHom.comp_apply, endos_q, endos_p, endos_a, map_neg, map_add, map_div₀,
      AlgHom.id_apply] <;> ring

/-- `(q, p, a) ↦ (-q, q ^ 2 - p, 1 - a)`. -/
noncomputable def PK : KK ≃ₐ[ℂ] KK := AlgEquiv.ofAlgHom _ _ endoP_comp endoP_comp
/-- `(q, p, a) ↦ (q + a / p, p, -a)`. -/
noncomputable def sK : KK ≃ₐ[ℂ] KK := AlgEquiv.ofAlgHom _ _ endos_comp endos_comp

theorem PK_q : PK qK = -qK := endoP_q
theorem PK_p : PK pK = qK ^ 2 - pK := endoP_p
theorem PK_a : PK aK = 1 - aK := endoP_a
theorem sK_q : sK qK = qK + aK / pK := endos_q
theorem sK_p : sK pK = pK := endos_p
theorem sK_a : sK aK = -aK := endos_a
theorem PK_PK (x : KK) : PK (PK x) = x := DFunLike.congr_fun endoP_comp x
theorem sK_sK (x : KK) : sK (sK x) = x := DFunLike.congr_fun endos_comp x


section Loc
variable {K : Type} [Field K] [Algebra ℂ K]

/-- The subring of `K` generated by `A` and `1 / g`. -/
def loc (A : Subalgebra ℂ K) (g : K) : Subalgebra ℂ K :=
  Algebra.adjoin ℂ (insert g⁻¹ (A : Set K))

theorem le_loc (A : Subalgebra ℂ K) (g : K) : A ≤ loc A g :=
  fun _ h => Algebra.subset_adjoin (Set.mem_insert_of_mem _ h)

theorem inv_mem_loc (A : Subalgebra ℂ K) (g : K) : g⁻¹ ∈ loc A g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem map_eq_of_invol (σ : K ≃ₐ[ℂ] K) (hσ : ∀ x, σ (σ x) = x) {A B : Subalgebra ℂ K}
    (h1 : ∀ x ∈ A, σ x ∈ B) (h2 : ∀ x ∈ B, σ x ∈ A) : A.map σ.toAlgHom = B := by
  refine le_antisymm ?_ fun x hx => ⟨σ x, h2 x hx, hσ x⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h1 x hx

theorem adj3_maps (σ : K ≃ₐ[ℂ] K) {x y z : K} {B : Subalgebra ℂ K}
    (hx : σ x ∈ B) (hy : σ y ∈ B) (hz : σ z ∈ B) :
    ∀ w ∈ Algebra.adjoin ℂ {x, y, z}, σ w ∈ B := by
  have h : Algebra.adjoin ℂ {x, y, z} ≤ B.comap σ.toAlgHom := by
    refine Algebra.adjoin_le ?_
    rintro w (rfl | rfl | rfl)
    exacts [hx, hy, hz]
  exact fun w hw => h hw

theorem loc_maps (σ : K ≃ₐ[ℂ] K) {A B : Subalgebra ℂ K} {g : K}
    (hA : ∀ x ∈ A, σ x ∈ B) (hg : (σ g)⁻¹ ∈ B) : ∀ x ∈ loc A g, σ x ∈ B := by
  have h : loc A g ≤ B.comap σ.toAlgHom := by
    refine Algebra.adjoin_le ?_
    rintro w (rfl | hw)
    · change σ g⁻¹ ∈ B
      rwa [map_inv₀]
    · exact hA w hw
  exact fun w hw => h hw

variable {q p a : K} (hq0 : q ≠ 0) (hp0 : p ≠ 0) (hg0 : p * q + a ≠ 0)

theorem mem3 (x y z : K) : x ∈ Algebra.adjoin ℂ {x, y, z} ∧ y ∈ Algebra.adjoin ℂ {x, y, z} ∧
    z ∈ Algebra.adjoin ℂ {x, y, z} :=
  ⟨Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp),
    Algebra.subset_adjoin (by simp)⟩

theorem P_maps_A0 (σ : K ≃ₐ[ℂ] K) (hq : σ q = -q) (hp : σ p = q ^ 2 - p) (ha : σ a = 1 - a) :
    ∀ w ∈ Algebra.adjoin ℂ {q, p, a}, σ w ∈ Algebra.adjoin ℂ {q, p, a} := by
  obtain ⟨h1, h2, h3⟩ := mem3 q p a
  refine adj3_maps σ ?_ ?_ ?_
  · rw [hq]; exact neg_mem h1
  · rw [hp]; exact sub_mem (pow_mem h1 2) h2
  · rw [ha]; exact sub_mem (one_mem _) h3

section s
variable (σ : K ≃ₐ[ℂ] K) (hq : σ q = q + a / p) (hp : σ p = p) (ha : σ a = -a)
include hq hp ha

theorem s_maps_1 : ∀ w ∈ loc (Algebra.adjoin ℂ {q, p, a}) p,
    σ w ∈ loc (Algebra.adjoin ℂ {q, p, a}) p := by
  obtain ⟨h1, h2, h3⟩ := mem3 q p a
  have hi := inv_mem_loc (Algebra.adjoin ℂ {q, p, a}) p
  have hl := le_loc (Algebra.adjoin ℂ {q, p, a}) p
  refine loc_maps σ (adj3_maps σ ?_ ?_ ?_) ?_
  · rw [hq, div_eq_mul_inv]; exact add_mem (hl h1) (mul_mem (hl h3) hi)
  · rw [hp]; exact hl h2
  · rw [ha]; exact neg_mem (hl h3)
  · rw [hp]; exact hi

include hq0 hp0 in
theorem s_maps_2 : ∀ w ∈ loc (Algebra.adjoin ℂ {q, p, a}) (p * q + a),
    σ w ∈ loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (p * q) := by
  obtain ⟨h1, h2, h3⟩ := mem3 q⁻¹ (-(p * q ^ 2 + a * q)) a
  have hi := inv_mem_loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (p * q)
  have hl := le_loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (p * q)
  have hpq : p * q ∈ Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a} := by
    have e : p * q = -(q⁻¹ * -(p * q ^ 2 + a * q)) - a := by field_simp; ring
    rw [e]; exact sub_mem (neg_mem (mul_mem h1 h2)) h3
  refine loc_maps σ (adj3_maps σ ?_ ?_ ?_) ?_
  · have e : q + a / p = -(-(p * q ^ 2 + a * q) * (p * q)⁻¹) := by field_simp
    rw [hq, e]; exact neg_mem (mul_mem (hl h2) hi)
  · have e : p = p * q * q⁻¹ := by field_simp
    have m := mul_mem (hl hpq) (hl h1)
    rw [← e] at m
    rwa [hp]
  · rw [ha]; exact neg_mem (hl h3)
  · have e : σ (p * q + a) = p * q := by
      rw [map_add, map_mul, hq, hp, ha]; field_simp; ring
    rw [e]; exact hi

include hq0 hp0 in
theorem s_f : σ (-(p * q ^ 2 + a * q)) = -(p * q ^ 2 + a * q) := by
  rw [map_neg, map_add, map_mul, map_mul, map_pow, hq, hp, ha]; field_simp; ring

include hq0 hp0 hg0 in
theorem s_u : σ q⁻¹ = p * (p * q + a)⁻¹ := by
  have e : q + a / p = (p * q + a) / p := by field_simp
  rw [map_inv₀, hq, e, inv_div, div_eq_mul_inv]

include hq0 hp0 hg0 in
theorem s_maps_2' : ∀ w ∈ loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (p * q),
    σ w ∈ loc (Algebra.adjoin ℂ {q, p, a}) (p * q + a) := by
  obtain ⟨h1, h2, h3⟩ := mem3 q p a
  have hi := inv_mem_loc (Algebra.adjoin ℂ {q, p, a}) (p * q + a)
  have hl := le_loc (Algebra.adjoin ℂ {q, p, a}) (p * q + a)
  refine loc_maps σ (adj3_maps σ ?_ ?_ ?_) ?_
  · rw [s_u hq0 hp0 hg0 σ hq hp ha]; exact mul_mem (hl h2) hi
  · rw [s_f hq0 hp0 σ hq hp ha]
    exact hl (neg_mem (add_mem (mul_mem h2 (pow_mem h1 2)) (mul_mem h3 h1)))
  · rw [ha]; exact neg_mem (hl h3)
  · have e : σ (p * q) = p * q + a := by
      rw [map_mul, hq, hp]; field_simp
    rw [e]; exact hi

include hq0 hp0 hg0 in
theorem s_maps_3 : ∀ w ∈ loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a})
      (-(p * q ^ 2 + a * q)),
    σ w ∈ loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (-(p * q ^ 2 + a * q)) := by
  obtain ⟨h1, h2, h3⟩ := mem3 q⁻¹ (-(p * q ^ 2 + a * q)) a
  have hi := inv_mem_loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (-(p * q ^ 2 + a * q))
  have hl := le_loc (Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a}) (-(p * q ^ 2 + a * q))
  have hpq : p * q ∈ Algebra.adjoin ℂ {q⁻¹, -(p * q ^ 2 + a * q), a} := by
    have e : p * q = -(q⁻¹ * -(p * q ^ 2 + a * q)) - a := by field_simp; ring
    rw [e]; exact sub_mem (neg_mem (mul_mem h1 h2)) h3
  refine loc_maps σ (adj3_maps σ ?_ ?_ ?_) ?_
  · have e : p * (p * q + a)⁻¹ = -(p * q * (-(p * q ^ 2 + a * q))⁻¹) := by
      rw [show -(p * q ^ 2 + a * q) = -(q * (p * q + a)) by ring]
      field_simp
    rw [s_u hq0 hp0 hg0 σ hq hp ha, e]; exact neg_mem (mul_mem (hl hpq) hi)
  · rw [s_f hq0 hp0 σ hq hp ha]; exact hl h2
  · rw [ha]; exact neg_mem (hl h3)
  · rw [s_f hq0 hp0 σ hq hp ha]; exact hi

variable {u v E D : K} (hu : u = -q⁻¹) (hv : v = -((q ^ 2 - p) * q ^ 2 - (1 - a) * q))
  (hE : E = 1 + (1 - a) * u ^ 3 + u ^ 4 * v) (hD : D = 1 + (1 - 2 * a) * u ^ 3 + u ^ 4 * v)

omit hq hp ha in
include hq0 hu hv hE in
theorem E_eq : E = p / q ^ 2 := by
  rw [hE, hu, hv]; field_simp; ring

omit hq hp ha in
include hq0 hu hv hD in
theorem D_eq : D = (p * q + a) / q ^ 3 := by
  rw [hD, hu, hv]; field_simp; ring

include hq0 hp0 hg0 hu hv hE hD

theorem s_um : σ u = u * E / D := by
  rw [E_eq hq0 hu hv hE, D_eq hq0 hu hv hD, hu, map_neg, s_u hq0 hp0 hg0 σ hq hp ha]
  field_simp

theorem s_E : σ E = E ^ 3 / D ^ 2 := by
  have e : q + a / p = (p * q + a) / p := by field_simp
  rw [E_eq hq0 hu hv hE, D_eq hq0 hu hv hD, map_div₀, map_pow, hp, hq, e]
  field_simp

theorem s_D : σ D = E ^ 4 / D ^ 3 := by
  have e : q + a / p = (p * q + a) / p := by field_simp
  rw [E_eq hq0 hu hv hE, D_eq hq0 hu hv hD, map_div₀, map_pow, map_add, map_mul, ha, hp, hq, e]
  field_simp
  ring

theorem s_vm : σ v = (E ^ 3 * D ^ 2 - D ^ 4 - (1 + a) * u ^ 3 * E ^ 3 * D) / (u ^ 4 * E ^ 4) := by
  have e : q + a / p = (p * q + a) / p := by field_simp
  have h : σ v = -((((p * q + a) / p) ^ 2 - p) * ((p * q + a) / p) ^ 2
      - (1 + a) * ((p * q + a) / p)) := by
    rw [hv]
    simp only [map_neg, map_sub, map_mul, map_pow, map_one, hq, hp, ha, e, sub_neg_eq_add]
  rw [h, E_eq hq0 hu hv hE, D_eq hq0 hu hv hD, hu]
  field_simp
  ring

end s

/-- The cofactor in the formula for `s v`. -/
theorem quot_id {u v a E D d t : K} (hE : E = 1 + (1 - a) * u ^ 3 + u ^ 4 * v)
    (hD : D = 1 + (1 - 2 * a) * u ^ 3 + u ^ 4 * v) (hd : d = 1 - 2 * a + u * v) (ht : t = u ^ 3) :
    E ^ 3 * D ^ 2 - D ^ 4 - (1 + a) * u ^ 3 * E ^ 3 * D = u ^ 4 * (v + u ^ 2 * (
      -d * (a + d) ^ 3 * (a - d + 1) * t ^ 3
      + (-a ^ 4 - 4 * a ^ 3 * d - a ^ 3 - 6 * a ^ 2 * d + 8 * a * d ^ 3 - 9 * a * d ^ 2
        + 4 * d ^ 4 - 4 * d ^ 3) * t ^ 2
      + (-2 * a ^ 3 - 3 * a ^ 2 + 12 * a * d ^ 2 - 9 * a * d + 6 * d ^ 3 - 6 * d ^ 2) * t
      + (8 * a * d - 3 * a + 4 * d ^ 2 - 4 * d))) := by
  have hE' : E = 1 + (d + a) * t := by rw [hE, hd, ht]; ring
  have hD' : D = 1 + d * t := by rw [hD, hd, ht]; ring
  have hv : u ^ 4 * v = (d + 2 * a - 1) * t := by rw [hd, ht]; ring
  rw [mul_add, hv, ← mul_assoc, show u ^ 4 * u ^ 2 = t ^ 2 by rw [ht]; ring, ← ht, hE', hD']
  ring

theorem s_maps_4 (σ : K ≃ₐ[ℂ] K) (hq0 : q ≠ 0) (hp0 : p ≠ 0) (hg0 : p * q + a ≠ 0)
    (hq : σ q = q + a / p) (hp : σ p = p) (ha : σ a = -a)
    {u v E D : K} (hu : u = -q⁻¹) (hv : v = -((q ^ 2 - p) * q ^ 2 - (1 - a) * q))
    (hE : E = 1 + (1 - a) * u ^ 3 + u ^ 4 * v)
    (hD : D = 1 + (1 - 2 * a) * u ^ 3 + u ^ 4 * v) :
    ∀ w ∈ loc (Algebra.adjoin ℂ {u, v, 1 - a}) (E * D),
      σ w ∈ loc (Algebra.adjoin ℂ {u, v, 1 - a}) (E * D) := by
  obtain ⟨h1, h2, h3⟩ := mem3 u v (1 - a)
  have hi := inv_mem_loc (Algebra.adjoin ℂ {u, v, 1 - a}) (E * D)
  have hl := le_loc (Algebra.adjoin ℂ {u, v, 1 - a}) (E * D)
  set B := loc (Algebra.adjoin ℂ {u, v, 1 - a}) (E * D)
  have hu0 : u ≠ 0 := by rw [hu]; exact neg_ne_zero.mpr (inv_ne_zero hq0)
  have hE0 : E ≠ 0 := by rw [E_eq hq0 hu hv hE]; exact div_ne_zero hp0 (pow_ne_zero 2 hq0)
  have hD0 : D ≠ 0 := by rw [D_eq hq0 hu hv hD]; exact div_ne_zero hg0 (pow_ne_zero 3 hq0)
  let U : B := ⟨u, hl h1⟩
  let Vv : B := ⟨v, hl h2⟩
  let Aa : B := 1 - ⟨1 - a, hl h3⟩
  let I : B := ⟨(E * D)⁻¹, hi⟩
  let Ee : B := 1 + (1 - Aa) * U ^ 3 + U ^ 4 * Vv
  let Dd : B := 1 + (1 - 2 * Aa) * U ^ 3 + U ^ 4 * Vv
  have cA : (Aa : K) = a := sub_sub_cancel 1 a
  have cE : (Ee : K) = E := by
    change 1 + (1 - (Aa : K)) * u ^ 3 + u ^ 4 * v = E
    rw [cA, hE]
  have cD : (Dd : K) = D := by
    change 1 + (1 - 2 * (Aa : K)) * u ^ 3 + u ^ 4 * v = D
    rw [cA, hD]
  have mE : E ∈ B := cE ▸ Ee.2
  have mD : D ∈ B := cD ▸ Dd.2
  have mEi : E⁻¹ ∈ B := by
    have e : E⁻¹ = D * (E * D)⁻¹ := by field_simp
    rw [e]; exact mul_mem mD hi
  have mDi : D⁻¹ ∈ B := by
    have e : D⁻¹ = E * (E * D)⁻¹ := by field_simp
    rw [e]; exact mul_mem mE hi
  have ma : a ∈ B := cA ▸ Aa.2
  refine loc_maps σ (adj3_maps σ ?_ ?_ ?_) ?_
  · rw [s_um hq0 hp0 hg0 σ hq hp ha hu hv hE hD, div_eq_mul_inv]
    exact mul_mem (mul_mem (hl h1) mE) mDi
  · rw [s_vm hq0 hp0 hg0 σ hq hp ha hu hv hE hD, quot_id hE hD rfl rfl,
      mul_div_mul_left _ _ (pow_ne_zero 4 hu0), div_eq_mul_inv, ← inv_pow]
    refine mul_mem ?_ (pow_mem mEi 4)
    let d : B := 1 - 2 * Aa + U * Vv
    let t : B := U ^ 3
    have h := (Vv + U ^ 2 * (
      -d * (Aa + d) ^ 3 * (Aa - d + 1) * t ^ 3
      + (-Aa ^ 4 - 4 * Aa ^ 3 * d - Aa ^ 3 - 6 * Aa ^ 2 * d + 8 * Aa * d ^ 3 - 9 * Aa * d ^ 2
        + 4 * d ^ 4 - 4 * d ^ 3) * t ^ 2
      + (-2 * Aa ^ 3 - 3 * Aa ^ 2 + 12 * Aa * d ^ 2 - 9 * Aa * d + 6 * d ^ 3 - 6 * d ^ 2) * t
      + (8 * Aa * d - 3 * Aa + 4 * d ^ 2 - 4 * d))).2
    have cd : (d : K) = 1 - 2 * a + u * v := by
      change 1 - 2 * (Aa : K) + u * v = _
      rw [cA]
    have ct : (t : K) = u ^ 3 := rfl
    have cU : (U : K) = u := rfl
    have cV : (Vv : K) = v := rfl
    push_cast at h
    rw [cd, ct, cA, cU, cV] at h
    exact h
  · rw [map_sub, map_one, ha]
    exact sub_mem (one_mem _) (neg_mem ma)
  · have e : (σ (E * D))⁻¹ = D ^ 5 * E⁻¹ ^ 7 := by
      rw [map_mul, s_E hq0 hp0 hg0 σ hq hp ha hu hv hE hD,
        s_D hq0 hp0 hg0 σ hq hp ha hu hv hE hD]
      field_simp
    rw [e]; exact mul_mem (pow_mem mD 5) (pow_mem mEi 7)

end Loc

section Loc2
variable {K : Type} [Field K] [Algebra ℂ K]

theorem mem_loc {A : Subalgebra ℂ K} {g : K} (hg : g ∈ A) (hg0 : g ≠ 0) {x : K}
    (hx : x ∈ loc A g) : ∃ n : ℕ, x * g ^ n ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with rfl | h
    · exact ⟨1, by rw [pow_one, inv_mul_cancel₀ hg0]; exact one_mem _⟩
    · exact ⟨0, by rwa [pow_zero, mul_one]⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [show (x + y) * g ^ (n + m) = x * g ^ n * g ^ m + y * g ^ m * g ^ n by ring]
    exact add_mem (mul_mem hn (pow_mem hg m)) (mul_mem hm (pow_mem hg n))
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [show x * y * g ^ (n + m) = x * g ^ n * (y * g ^ m) by ring]
    exact mul_mem hn hm

/-- The inclusion of `A` in `loc A g`. -/
def locHom (A : Subalgebra ℂ K) (g : K) : A →+* loc A g :=
  (Subalgebra.inclusion (le_loc A g)).toRingHom

theorem loc_isLocalization {A : Subalgebra ℂ K} {g : K} (hg : g ∈ A) (hg0 : g ≠ 0) :
    let := (locHom A g).toAlgebra
    IsLocalization.Away (⟨g, hg⟩ : A) (loc A g) := by
  let := (locHom A g).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (locHom A g ((⟨g, hg⟩ : A) ^ n))
    rw [map_pow]
    refine IsUnit.pow n (IsUnit.of_mul_eq_one ⟨g⁻¹, inv_mem_loc A g⟩ (Subtype.ext ?_))
    exact mul_inv_cancel₀ hg0
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := mem_loc hg hg0 hx
    exact ⟨(⟨x * g ^ n, hn⟩, ⟨_, n, rfl⟩), Subtype.ext rfl⟩
  · intro x y h
    refine ⟨1, ?_⟩
    have h' : ((algebraMap A (loc A g) x : loc A g) : K) = (algebraMap A (loc A g) y : loc A g) := by
      rw [h]
    rw [show x = y from Subtype.ext h']

theorem frac_of_le {A B : Subalgebra ℂ K} (h : A ≤ B) [IsFractionRing A K] :
    IsFractionRing B K :=
  IsFractionRing.of_field _ _ fun z => by
    obtain ⟨n, d, -, e⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨⟨n, h n.2⟩, ⟨d, h d.2⟩, e.symm⟩

theorem loc_frac (A : Subalgebra ℂ K) (g : K) [IsFractionRing A K] :
    IsFractionRing (loc A g) K := frac_of_le (le_loc A g)

theorem loc_closed {A : Subalgebra ℂ K} {g : K} (hg : g ∈ A) (hg0 : g ≠ 0)
    [IsIntegrallyClosed A] : IsIntegrallyClosed (loc A g) := by
  let := (locHom A g).toAlgebra
  have := loc_isLocalization hg hg0
  refine isIntegrallyClosed_of_isLocalization (loc A g) (Submonoid.powers (⟨g, hg⟩ : A)) ?_
  exact powers_le_nonZeroDivisors_of_noZeroDivisors fun h => hg0 (congrArg Subtype.val h)

theorem loc_chart {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X} {A : Subalgebra ℂ K}
    {d : Spec (CommRingCat.of A) ⟶ X} (hd : IsChart η A d) {g : K} (hg : g ∈ A) (hg0 : g ≠ 0) :
    IsChart η (loc A g) (Spec.map (CommRingCat.ofHom (locHom A g)) ≫ d) ∧
      Set.range (Spec.map (CommRingCat.ofHom (locHom A g)) ≫ d) =
        d '' {P | (⟨g, hg⟩ : A) ∉ P.asIdeal} := by
  let := (locHom A g).toAlgebra
  have := loc_isLocalization hg hg0
  have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (locHom A g))) :=
    IsOpenImmersion.of_isLocalization (S := loc A g) (⟨g, hg⟩ : A)
  have h2 := hd.1
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← hd.2]
    rfl
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    congr 1
    exact PrimeSpectrum.localization_away_comap_range (loc A g) (⟨g, hg⟩ : A)

end Loc2


/-! The concrete ring facts. -/

/-- The third chart ring. -/
noncomputable def Am : Subalgebra ℂ KK := Ap.map PK.toAlgHom
noncomputable def uM : KK := PK qK⁻¹
noncomputable def vM : KK := PK fK
noncomputable def EK : KK := 1 + (1 - aK) * uM ^ 3 + uM ^ 4 * vM
noncomputable def DK : KK := 1 + (1 - 2 * aK) * uM ^ 3 + uM ^ 4 * vM

theorem uM_eq : uM = -qK⁻¹ := by rw [uM, map_inv₀, PK_q]; exact inv_neg
theorem vM_eq : vM = -((qK ^ 2 - pK) * qK ^ 2 - (1 - aK) * qK) := by
  rw [vM, fK, map_neg, map_add, map_mul, map_mul, map_pow, PK_q, PK_p, PK_a]; ring

theorem Am_eq : Am = Algebra.adjoin ℂ {uM, vM, 1 - aK} := by
  rw [Am, Ap, AlgHom.map_adjoin, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  rw [← PK_a]
  rfl

theorem PK_A0 : A0.map PK.toAlgHom = A0 :=
  map_eq_of_invol PK PK_PK (P_maps_A0 PK PK_q PK_p PK_a) (P_maps_A0 PK PK_q PK_p PK_a)

theorem PK_Am : Am.map PK.toAlgHom = Ap := by
  refine map_eq_of_invol PK PK_PK ?_ fun x hx => ⟨x, hx, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  change PK (PK x) ∈ Ap
  rwa [PK_PK]

theorem sK_loc_p : (loc A0 pK).map sK.toAlgHom = loc A0 pK :=
  map_eq_of_invol sK sK_sK (s_maps_1 sK sK_q sK_p sK_a) (s_maps_1 sK sK_q sK_p sK_a)

theorem sK_loc_g : (loc A0 (pK * qK + aK)).map sK.toAlgHom = loc Ap (pK * qK) :=
  map_eq_of_invol sK sK_sK (s_maps_2 qK_ne pK_ne sK sK_q sK_p sK_a)
    (s_maps_2' qK_ne pK_ne gK_ne sK sK_q sK_p sK_a)

theorem sK_loc_pq : (loc Ap (pK * qK)).map sK.toAlgHom = loc A0 (pK * qK + aK) :=
  map_eq_of_invol sK sK_sK (s_maps_2' qK_ne pK_ne gK_ne sK sK_q sK_p sK_a)
    (s_maps_2 qK_ne pK_ne sK sK_q sK_p sK_a)

theorem sK_loc_f : (loc Ap fK).map sK.toAlgHom = loc Ap fK :=
  map_eq_of_invol sK sK_sK (s_maps_3 qK_ne pK_ne gK_ne sK sK_q sK_p sK_a)
    (s_maps_3 qK_ne pK_ne gK_ne sK sK_q sK_p sK_a)

theorem sK_loc_ED : (loc Am (EK * DK)).map sK.toAlgHom = loc Am (EK * DK) := by
  have h := s_maps_4 sK qK_ne pK_ne gK_ne sK_q sK_p sK_a uM_eq vM_eq
    (E := EK) (D := DK) rfl rfl
  rw [← Am_eq] at h
  exact map_eq_of_invol sK sK_sK h h

theorem sK_f : sK fK = fK := s_f qK_ne pK_ne sK sK_q sK_p sK_a
theorem sK_u : sK qK⁻¹ = pK * (pK * qK + aK)⁻¹ := s_u qK_ne pK_ne gK_ne sK sK_q sK_p sK_a
theorem sK_um : sK uM = uM * EK / DK :=
  s_um qK_ne pK_ne gK_ne sK sK_q sK_p sK_a uM_eq vM_eq rfl rfl
theorem sK_E : sK EK = EK ^ 3 / DK ^ 2 :=
  s_E qK_ne pK_ne gK_ne sK sK_q sK_p sK_a uM_eq vM_eq rfl rfl
theorem sK_D : sK DK = EK ^ 4 / DK ^ 3 :=
  s_D qK_ne pK_ne gK_ne sK sK_q sK_p sK_a uM_eq vM_eq rfl rfl
theorem EK_eq : EK = pK / qK ^ 2 := E_eq qK_ne uM_eq vM_eq rfl
theorem DK_eq : DK = (pK * qK + aK) / qK ^ 3 := D_eq qK_ne uM_eq vM_eq rfl
theorem EK_ne : EK ≠ 0 := by rw [EK_eq]; exact div_ne_zero pK_ne (pow_ne_zero 2 qK_ne)
theorem DK_ne : DK ≠ 0 := by rw [DK_eq]; exact div_ne_zero gK_ne (pow_ne_zero 3 qK_ne)

theorem pK_mem_Ap : pK * qK ∈ Ap ∧ pK ∈ Ap := by
  obtain ⟨h1, h2, h3⟩ := mem3 qK⁻¹ fK aK
  have := qK_ne
  have e : pK * qK = -(qK⁻¹ * fK) - aK := by rw [fK]; field_simp; ring
  have h : pK * qK ∈ Ap := by rw [e]; exact sub_mem (neg_mem (mul_mem h1 h2)) h3
  refine ⟨h, ?_⟩
  have m := mul_mem h h1
  rwa [mul_inv_cancel_right₀ qK_ne] at m

theorem EK_mem_Am : EK ∈ Am ∧ DK ∈ Am := by
  rw [Am_eq]
  obtain ⟨h1, h2, h3⟩ := mem3 uM vM (1 - aK)
  have ha : aK ∈ Algebra.adjoin ℂ {uM, vM, 1 - aK} := by
    have m := sub_mem (one_mem _) h3
    rwa [sub_sub_cancel] at m
  have h2a : 1 - 2 * aK ∈ Algebra.adjoin ℂ {uM, vM, 1 - aK} := by
    rw [two_mul, ← sub_sub]; exact sub_mem h3 ha
  exact ⟨add_mem (add_mem (one_mem _) (mul_mem h3 (pow_mem h1 3))) (mul_mem (pow_mem h1 4) h2),
    add_mem (add_mem (one_mem _) (mul_mem h2a (pow_mem h1 3))) (mul_mem (pow_mem h1 4) h2)⟩

theorem map_frac (σ : KK ≃ₐ[ℂ] KK) (A : Subalgebra ℂ KK) [h : IsFractionRing A KK] :
    IsFractionRing (A.map σ.toAlgHom) KK := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨n, d, -, e⟩ := IsFractionRing.div_surjective (A := A) (σ.symm z)
  refine ⟨⟨σ n, n, n.2, rfl⟩, ⟨σ d, d, d.2, rfl⟩, ?_⟩
  change z = σ n / σ d
  rw [← map_div₀]
  exact (σ.symm_apply_eq.mp e.symm)

theorem map_closed (σ : KK ≃ₐ[ℂ] KK) (A : Subalgebra ℂ KK) [h : IsIntegrallyClosed A] :
    IsIntegrallyClosed (A.map σ.toAlgHom) :=
  .of_equiv (A.equivMapOfInjective σ.toAlgHom σ.injective).toRingEquiv

theorem Am_frac : IsFractionRing Am KK := by
  have := Ap_frac; exact map_frac PK Ap
theorem Am_closed : IsIntegrallyClosed Am := by
  have := Ap_closed; exact map_closed PK Ap


theorem aK_mem_A0 : aK ∈ A0 := Algebra.subset_adjoin (by simp)
theorem aK_mem_Ap : aK ∈ Ap := Algebra.subset_adjoin (by simp)

/-- The coordinate ring of the contracted cone. -/
noncomputable def b_R : Subalgebra ℂ KK := Algebra.adjoin ℂ {pK, pK * qK, fK, aK}

theorem b_p : pK ∈ b_R := Algebra.subset_adjoin (by simp)
theorem b_g : pK * qK ∈ b_R := Algebra.subset_adjoin (by simp)
theorem b_f : fK ∈ b_R := Algebra.subset_adjoin (by simp)
theorem b_a : aK ∈ b_R := Algebra.subset_adjoin (by simp)
theorem b_q0 : qK ∈ A0 := Algebra.subset_adjoin (by simp)
theorem b_p0 : pK ∈ A0 := Algebra.subset_adjoin (by simp)
theorem b_up : qK⁻¹ ∈ Ap := Algebra.subset_adjoin (by simp)
theorem b_fp : fK ∈ Ap := Algebra.subset_adjoin (by simp)
theorem b_f0 : fK ∈ A0 := by
  unfold fK
  exact neg_mem (add_mem (mul_mem b_p0 (pow_mem b_q0 2)) (mul_mem aK_mem_A0 b_q0))

theorem b_R_le : b_R ≤ A0 := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl | rfl)
  · exact b_p0
  · exact mul_mem b_p0 b_q0
  · exact b_f0
  · exact aK_mem_A0

theorem b_R_le' : b_R ≤ Ap := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl | rfl)
  · exact pK_mem_Ap.2
  · exact pK_mem_Ap.1
  · exact b_fp
  · exact aK_mem_Ap

theorem b_qg : qK * (pK * qK) = -fK - aK * qK := by unfold fK; ring

theorem b_stable {K : Type} [CommRing K] [Algebra ℂ K] (s : Set K) (M : Submodule ℂ K)
    (h1 : (1 : K) ∈ M) (h : ∀ x ∈ s, ∀ m ∈ M, x * m ∈ M) : ∀ z ∈ Algebra.adjoin ℂ s, z ∈ M := by
  intro z hz
  have key : ∀ m ∈ M, z * m ∈ M := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap r =>
      intro m hm
      rw [← Algebra.smul_def]
      exact M.smul_mem r hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [add_mul]
      exact add_mem (hx m hm) (hy m hm)
    | mul x y _ _ hx hy =>
      intro m hm
      rw [mul_assoc]
      exact hx _ (hy m hm)
  simpa using key 1 h1

/-- Coefficients in `f`, `a`. -/
noncomputable def b_be : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] KK := MvPolynomial.aeval ![fK, aK]

theorem b_be_mem (b : MvPolynomial (Fin 2) ℂ) : b_be b ∈ b_R := by
  have h : (MvPolynomial.aeval (R := ℂ) ![fK, aK]).range ≤ b_R := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact b_f
    · exact b_a
  exact h ⟨b, rfl⟩

theorem b_inj : Function.Injective (Polynomial.eval₂RingHom b_be.toRingHom qK⁻¹) := by
  have hi := indep_of_frac _ Ap_frac'
  have hc : ((Polynomial.eval₂RingHom b_be.toRingHom qK⁻¹).comp
      (MvPolynomial.finSuccEquiv ℂ 2).toRingEquiv.toRingHom) =
      (MvPolynomial.aeval (R := ℂ) ![qK⁻¹, fK, aK]).toRingHom := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_apply]
      · simp [MvPolynomial.finSuccEquiv_apply, b_be]
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨P', rfl⟩ := (MvPolynomial.finSuccEquiv ℂ 2).surjective P
  have h2 := RingHom.congr_fun hc P'
  have h3 : MvPolynomial.aeval (R := ℂ) ![qK⁻¹, fK, aK] P' = 0 := h2.symm.trans hP
  have h4 : P' = 0 := hi (h3.trans (map_zero _).symm)
  rw [h4, map_zero]

theorem b_Ap_poly (z : KK) (hz : z ∈ Ap) :
    ∃ c : Polynomial (MvPolynomial (Fin 2) ℂ), z = Polynomial.eval₂ b_be.toRingHom qK⁻¹ c := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro x (rfl | rfl | rfl)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C (MvPolynomial.X 0), by simp [b_be]⟩
    · exact ⟨Polynomial.C (MvPolynomial.X 1), by simp [b_be]⟩
  · intro r
    exact ⟨Polynomial.C (MvPolynomial.C r), by simp [b_be]⟩
  · rintro x y _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by rw [Polynomial.eval₂_add]⟩
  · rintro x y _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, by rw [Polynomial.eval₂_mul]⟩

theorem b_no_pole (h c : Polynomial (MvPolynomial (Fin 2) ℂ))
    (H : qK * Polynomial.eval₂ b_be.toRingHom qK h = Polynomial.eval₂ b_be.toRingHom qK⁻¹ c) :
    Polynomial.eval₂ b_be.toRingHom qK⁻¹ c = 0 := by
  have hq := qK_ne
  have h1 : Polynomial.eval₂ b_be.toRingHom qK⁻¹ h.reverse * qK ^ h.natDegree =
      Polynomial.eval₂ b_be.toRingHom qK h := by
    let := invertibleOfNonzero hq
    have := Polynomial.eval₂_reverse_mul_pow b_be.toRingHom qK h
    rwa [invOf_eq_inv] at this
  have h2 : h.reverse = Polynomial.X ^ (h.natDegree + 1) * c := by
    apply b_inj
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [← H, ← h1]
    generalize Polynomial.eval₂ b_be.toRingHom qK⁻¹ h.reverse = w
    rw [inv_pow]
    field_simp
    ring
  have h3 : c = 0 := by
    by_contra hc
    have h4 : (Polynomial.X ^ (h.natDegree + 1) * c).natDegree = h.natDegree + 1 + c.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hc,
        Polynomial.natDegree_X_pow]
    have h5 := Polynomial.reverse_natDegree_le h
    rw [h2, h4] at h5
    omega
  rw [h3, Polynomial.eval₂_zero]

/-- Elements of `R` plus polynomials in `q` without constant term. -/
noncomputable def b_M : Submodule ℂ KK where
  carrier := {z | ∃ r ∈ b_R, ∃ h : Polynomial (MvPolynomial (Fin 2) ℂ),
    z = r + qK * Polynomial.eval₂ b_be.toRingHom qK h}
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, hr, h, rfl⟩ ⟨r', hr', h', rfl⟩
    exact ⟨r + r', add_mem hr hr', h + h', by rw [Polynomial.eval₂_add]; ring⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, h, rfl⟩
    refine ⟨c • r, b_R.smul_mem hr c, Polynomial.C (MvPolynomial.C c) * h, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have : b_be.toRingHom (MvPolynomial.C c) = algebraMap ℂ KK c := by simp [b_be]
    rw [this, Algebra.smul_def, Algebra.smul_def]
    ring

theorem b_M_R {r : KK} (hr : r ∈ b_R) : r ∈ b_M := ⟨r, hr, 0, by simp⟩
theorem b_M_q (h : Polynomial (MvPolynomial (Fin 2) ℂ)) :
    qK * Polynomial.eval₂ b_be.toRingHom qK h ∈ b_M := ⟨0, zero_mem _, h, by simp⟩
theorem b_M_be (b : MvPolynomial (Fin 2) ℂ) {z : KK} (hz : z ∈ b_M) : b_be b * z ∈ b_M := by
  obtain ⟨r, hr, h, rfl⟩ := hz
  refine ⟨b_be b * r, mul_mem (b_be_mem b) hr, Polynomial.C b * h, ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  change _ = _ + qK * (b_be b * _)
  ring
theorem b_M_f {z : KK} (hz : z ∈ b_M) : fK * z ∈ b_M := by
  have := b_M_be (MvPolynomial.X 0) hz
  simpa [b_be] using this
theorem b_M_a {z : KK} (hz : z ∈ b_M) : aK * z ∈ b_M := by
  have := b_M_be (MvPolynomial.X 1) hz
  simpa [b_be] using this
theorem b_split (h : Polynomial (MvPolynomial (Fin 2) ℂ)) :
    Polynomial.eval₂ b_be.toRingHom qK h =
      b_be (h.coeff 0) + qK * Polynomial.eval₂ b_be.toRingHom qK h.divX := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add h]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change _ * _ + b_be _ = _
  ring
theorem b_M_poly (h : Polynomial (MvPolynomial (Fin 2) ℂ)) :
    Polynomial.eval₂ b_be.toRingHom qK h ∈ b_M :=
  ⟨_, b_be_mem (h.coeff 0), h.divX, b_split h⟩

theorem b_M_qR : ∀ r ∈ b_R, qK * r ∈ b_M := by
  intro r hr
  have := b_stable {pK, pK * qK, fK, aK}
    (Subalgebra.toSubmodule b_R ⊓ b_M.comap (LinearMap.mulLeft ℂ qK)) ?_ ?_ r hr
  · exact this.2
  · refine ⟨one_mem b_R, ?_⟩
    change qK * 1 ∈ b_M
    have := b_M_q 1
    simpa using this
  · rintro x hx m ⟨hm, hm'⟩
    have hm : m ∈ b_R := hm
    have hm' : qK * m ∈ b_M := hm'
    refine ⟨show x * m ∈ b_R from mul_mem (Algebra.subset_adjoin hx) hm, ?_⟩
    change qK * (x * m) ∈ b_M
    rcases hx with rfl | rfl | rfl | rfl
    · rw [show qK * (pK * m) = pK * qK * m by ring]
      exact b_M_R (mul_mem b_g hm)
    · rw [show qK * (pK * qK * m) = -(fK * m) - aK * (qK * m) by
        rw [← mul_assoc, b_qg]; ring]
      exact sub_mem (neg_mem (b_M_R (mul_mem b_f hm))) (b_M_a hm')
    · rw [show qK * (fK * m) = fK * (qK * m) by ring]
      exact b_M_f hm'
    · rw [show qK * (aK * m) = aK * (qK * m) by ring]
      exact b_M_a hm'

theorem b_A0_le : ∀ z ∈ A0, z ∈ b_M := by
  refine b_stable _ b_M (b_M_R (one_mem _)) ?_
  rintro x hx m ⟨r, hr, h, rfl⟩
  rcases hx with rfl | rfl | rfl
  · rw [mul_add]
    refine add_mem (b_M_qR r hr) ?_
    have := b_M_q (Polynomial.X * h)
    rwa [Polynomial.eval₂_mul, Polynomial.eval₂_X] at this
  · rw [mul_add]
    refine add_mem (b_M_R (mul_mem b_p hr)) ?_
    rw [b_split h, show pK * (qK * (b_be (h.coeff 0) +
        qK * Polynomial.eval₂ b_be.toRingHom qK h.divX)) = pK * qK * b_be (h.coeff 0) +
        qK * (pK * qK) * Polynomial.eval₂ b_be.toRingHom qK h.divX by ring, b_qg]
    refine add_mem (b_M_R (mul_mem b_g (b_be_mem _))) ?_
    rw [show ∀ w : KK, (-fK - aK * qK) * w = -(fK * w) - aK * (qK * w) by intro w; ring]
    exact sub_mem (neg_mem (b_M_f (b_M_poly _))) (b_M_a (b_M_q _))
  · exact b_M_a ⟨r, hr, h, rfl⟩

theorem b_inf {z : KK} (h0 : z ∈ A0) (hp : z ∈ Ap) : z ∈ b_R := by
  obtain ⟨r, hr, h, rfl⟩ := b_A0_le z h0
  have h1 : qK * Polynomial.eval₂ b_be.toRingHom qK h ∈ Ap := by
    have := sub_mem hp (b_R_le' hr)
    rwa [add_sub_cancel_left] at this
  obtain ⟨c, hc⟩ := b_Ap_poly _ h1
  rw [hc, b_no_pole h c hc, add_zero]
  exact hr

theorem b_R_frac : IsFractionRing b_R KK := by
  have hp : pK ∈ IntermediateField.adjoin ℂ (b_R : Set KK) :=
    IntermediateField.subset_adjoin _ _ b_p
  have hg : pK * qK ∈ IntermediateField.adjoin ℂ (b_R : Set KK) :=
    IntermediateField.subset_adjoin _ _ b_g
  refine frac_of _ ?_ hp (IntermediateField.subset_adjoin _ _ b_a)
  have := mul_mem (inv_mem hp) hg
  rwa [inv_mul_cancel_left₀ pK_ne] at this

theorem b_int_le {R A : Subalgebra ℂ KK} (h : R ≤ A) (hf : IsFractionRing A KK)
    (hA : IsIntegrallyClosed A) {x : KK} (hx : IsIntegral R x) : x ∈ A := by
  let := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower R A KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff KK).mp hA hx.tower_top
  rw [← hy]
  exact y.2

theorem b_R_closed : IsIntegrallyClosed b_R := by
  have := b_R_frac
  refine (isIntegrallyClosed_iff KK).mpr fun {x} hx => ?_
  exact ⟨⟨x, b_inf (b_int_le b_R_le A0_frac A0_closed hx) (b_int_le b_R_le' Ap_frac Ap_closed hx)⟩,
    rfl⟩

theorem b_spec_normal (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    normalIntegralVariety (Spec (CommRingCat.of R)) := by
  refine ⟨inferInstance, fun x => ⟨inferInstance, ?_⟩⟩
  let P : PrimeSpectrum R := x
  have := P.isPrime
  have h : IsIntegrallyClosed (Localization.AtPrime P.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ P.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors _)
  exact h.of_equiv (Spec.stalkIso (CommRingCat.of R) x).commRingCatIsoToRingEquiv.symm

section Charts
variable {K : Type} [Field K] [Algebra ℂ K]

/-- The inclusion of subalgebras as a map of spectra. -/
noncomputable def b_incl {R A : Subalgebra ℂ K} (h : R ≤ A) :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

theorem b_chart_map {R A : Subalgebra ℂ K} (h : R ≤ A) {U : Scheme.{0}}
    {η : Spec (CommRingCat.of K) ⟶ U} {d : Spec (CommRingCat.of A) ⟶ U} (hd : IsChart η A d)
    (q : U ⟶ Spec (CommRingCat.of R))
    (hq : η ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R K))) : d ≫ q = b_incl h := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (d ≫ q)
  rw [← hφ, b_incl]
  congr 1
  have h1 : Spec.map (φ ≫ CommRingCat.ofHom A.val.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Spec.map_comp, hφ, ← Category.assoc, hd.2, hq]
  have h2 := Spec.map_injective h1
  ext x
  have h3 := congrArg (fun f => f.hom x) h2
  exact h3

theorem b_overlap_eq {A B : Subalgebra ℂ K} {U T : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ U}
    {d : Spec (CommRingCat.of A) ⟶ U} {d' : Spec (CommRingCat.of B) ⟶ U} (hd : IsChart η A d)
    (hd' : IsChart η B d') (t : U ⟶ T) [IsSeparated t] {w : K} (hw : w ∈ B) (hw0 : w ≠ 0)
    (hA : A ≤ loc B w) (ht : b_incl hA ≫ d ≫ t = b_incl (le_loc B w) ≫ d' ≫ t) :
    b_incl hA ≫ d = b_incl (le_loc B w) ≫ d' := by
  have h1 := loc_chart hd' hw hw0
  have := isDominant_spec_of_injective (loc B w).val.toRingHom Subtype.val_injective
  refine ext_of_isDominant_of_isSeparated t (by simpa using ht)
    (Spec.map (CommRingCat.ofHom (loc B w).val.toRingHom)) ?_
  refine Eq.trans ?_ h1.1.2.symm
  rw [← hd.2, b_incl, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem b_overlap {A B : Subalgebra ℂ K} {U T : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ U}
    {d : Spec (CommRingCat.of A) ⟶ U} {d' : Spec (CommRingCat.of B) ⟶ U} (hd : IsChart η A d)
    (hd' : IsChart η B d') (t : U ⟶ T) [IsSeparated t] {w : K} (hw : w ∈ B) (hw0 : w ≠ 0)
    (hA : A ≤ loc B w) (ht : b_incl hA ≫ d ≫ t = b_incl (le_loc B w) ≫ d' ≫ t)
    (P : Spec (CommRingCat.of B)) (hP : (⟨w, hw⟩ : B) ∉ P.asIdeal) : d' P ∈ Set.range d := by
  have h1 := loc_chart hd' hw hw0
  have h2 := b_overlap_eq hd hd' t hw hw0 hA ht
  have h3 : d' P ∈ Set.range (b_incl (le_loc B w) ≫ d') := by
    have := h1.2
    rw [show b_incl (le_loc B w) = Spec.map (CommRingCat.ofHom (locHom B w)) from rfl, this]
    exact ⟨P, hP, rfl⟩
  rw [← h2] at h3
  obtain ⟨z, hz⟩ := h3
  exact ⟨b_incl hA z, by rw [← hz]; rfl⟩

theorem b_iso_at {R A : Subalgebra ℂ K} (h : R ≤ A) {U : Scheme.{0}}
    {η : Spec (CommRingCat.of K) ⟶ U} {d : Spec (CommRingCat.of A) ⟶ U} (hd : IsChart η A d)
    (q : U ⟶ Spec (CommRingCat.of R))
    (hq : η ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R K))) {s : K} (hs : s ∈ R)
    (hs0 : s ≠ 0) (hA : A ≤ loc R s)
    (hU : ∀ x : U, (⟨s, hs⟩ : R) ∉ (q x).asIdeal → x ∈ Set.range d) :
    ∃ D : (Spec (CommRingCat.of R)).Opens,
      (D : Set (Spec (CommRingCat.of R))) = {P | (⟨s, hs⟩ : R) ∉ P.asIdeal} ∧
      IsIso (q ∣_ D) := by
  have hc : IsChart (Spec.map (CommRingCat.ofHom (algebraMap R K))) R
      (𝟙 (Spec (CommRingCat.of R))) := ⟨inferInstance, by rw [Category.comp_id]; rfl⟩
  have h1 := loc_chart hc hs hs0
  have h2 := loc_chart hd (h hs) hs0
  have hl : loc A s = loc R s := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x (rfl | hx)
      · exact inv_mem_loc R s
      · exact hA hx
    · refine Algebra.adjoin_mono ?_
      exact Set.insert_subset_insert h
  have h3 : ∃ e : Spec (CommRingCat.of (loc R s)) ⟶ U, IsChart η (loc R s) e ∧
      Set.range e = d '' {P | (⟨s, h hs⟩ : A) ∉ P.asIdeal} := by
    rw [← hl]
    exact ⟨_, h2⟩
  obtain ⟨e, he, hr⟩ := h3
  have h4 := b_chart_map (le_loc R s) he q hq
  have h5 : IsOpenImmersion (b_incl (le_loc R s)) := by
    have := h1.1.1
    rwa [Category.comp_id] at this
  have h6 : Set.range (b_incl (le_loc R s)) = {P | (⟨s, hs⟩ : R) ∉ P.asIdeal} := by
    have := h1.2
    rw [Category.comp_id] at this
    refine this.trans ?_
    ext P
    constructor
    · rintro ⟨P', hP', rfl⟩
      exact hP'
    · intro hP
      exact ⟨P, hP, rfl⟩
  have := he.1
  refine ⟨(b_incl (le_loc R s)).opensRange, h6, ?_⟩
  refine restrict_of_sq (MorphismProperty.isomorphisms Scheme.{0}) e (𝟙 _) q _ ?_ ?_ ?_
  · rw [h4, Category.id_comp]
  · intro x hx
    rw [h6] at hx
    obtain ⟨P, rfl⟩ := hU x hx
    rw [hr]
    refine ⟨P, ?_, rfl⟩
    have h7 : q (d P) = b_incl h P := by
      rw [← b_chart_map h hd q hq]; rfl
    rw [h7] at hx
    exact hx
  · exact MorphismProperty.isomorphisms.infer_property _

end Charts

theorem b_iso_sup {U V : Scheme.{0}} (q : U ⟶ V) {ι : Type} (D : ι → V.Opens)
    (h : ∀ i, IsIso (q ∣_ D i)) : IsIso (q ∣_ ⨆ i, D i) := by
  change MorphismProperty.isomorphisms Scheme.{0} _
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme.{0})
    (fun i => (⨆ i, D i).ι ⁻¹ᵁ D i) ?_).mpr fun i => ?_
  · rw [← Scheme.Hom.preimage_iSup]
    exact Scheme.Opens.ι_preimage_self _
  · change IsIso _
    have := h i
    have H := (isPullback_morphismRestrict (q ∣_ ⨆ i, D i) ((⨆ i, D i).ι ⁻¹ᵁ D i)).flip.paste_horiz
      (isPullback_morphismRestrict q (⨆ i, D i)).flip
    refine isIso_of_factor q (D i) H ?_
    rintro _ ⟨x, rfl⟩
    exact x.2

theorem b_incl_comp {K : Type} [Field K] [Algebra ℂ K] {R A L : Subalgebra ℂ K} (h1 : R ≤ A)
    (h2 : A ≤ L) : b_incl h2 ≫ b_incl h1 = b_incl (h1.trans h2) := by
  rw [b_incl, b_incl, b_incl, ← Spec.map_comp]
  rfl

theorem b_mem_mul {K : Type} [Field K] [Algebra ℂ K] {R A : Subalgebra ℂ K} (h : R ≤ A) {s w r : K}
    (hs : s ∈ R) (hw : w ∈ A) (hr : r ∈ A) (e : s = w * r) (P : Spec (CommRingCat.of A))
    (hu : (⟨w, hw⟩ : A) ∈ P.asIdeal) : (⟨s, hs⟩ : R) ∈ (b_incl h P).asIdeal := by
  have h1 : (⟨w, hw⟩ * ⟨r, hr⟩ : A) ∈ P.asIdeal := P.asIdeal.mul_mem_right ⟨r, hr⟩ hu
  have h2 : (⟨s, h hs⟩ : A) = ⟨w, hw⟩ * ⟨r, hr⟩ := Subtype.ext e
  rw [← h2] at h1
  exact h1

theorem b_chart_cast {K R : Type} [CommRing R] [Field K] [Algebra ℂ K] [Algebra R K] [Algebra ℂ R]
    [IsScalarTower ℂ R K] {U : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ U} (B : Subalgebra R K)
    (A : Subalgebra ℂ K) (h : B.restrictScalars ℂ = A) (d : Spec (CommRingCat.of B) ⟶ U)
    (hd : IsChart η B d) :
    ∃ d' : Spec (CommRingCat.of A) ⟶ U, IsChart η A d' ∧ Set.range d' = Set.range d := by
  subst h
  exact ⟨d, hd, rfl⟩

theorem b_chart0 : (chartRing b_R ![1, qK] 0).restrictScalars ℂ = A0 := by
  apply le_antisymm
  · intro x hx
    have hx : x ∈ Algebra.adjoin b_R (Set.range fun j => ![1, qK] j / ![1, qK] 0) := hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · simp [one_mem]
      · simpa using b_q0
    · intro r
      exact b_R_le r.2
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x y _ _ hx hy
      exact mul_mem hx hy
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | rfl | rfl)
    · have h : qK ∈ chartRing b_R ![1, qK] 0 :=
        Algebra.subset_adjoin (show qK ∈ Set.range _ from ⟨1, by simp⟩)
      exact h
    · have h : pK ∈ chartRing b_R ![1, qK] 0 := Subalgebra.algebraMap_mem _ (⟨pK, b_p⟩ : b_R)
      exact h
    · have h : aK ∈ chartRing b_R ![1, qK] 0 := Subalgebra.algebraMap_mem _ (⟨aK, b_a⟩ : b_R)
      exact h

theorem b_chart1 : (chartRing b_R ![1, qK] 1).restrictScalars ℂ = Ap := by
  apply le_antisymm
  · intro x hx
    have hx : x ∈ Algebra.adjoin b_R (Set.range fun j => ![1, qK] j / ![1, qK] 1) := hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · simpa using b_up
      · simp [div_self qK_ne, one_mem]
    · intro r
      exact b_R_le' r.2
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x y _ _ hx hy
      exact mul_mem hx hy
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | rfl | rfl)
    · have h : qK⁻¹ ∈ chartRing b_R ![1, qK] 1 :=
        Algebra.subset_adjoin (show qK⁻¹ ∈ Set.range _ from ⟨0, by simp⟩)
      exact h
    · have h : fK ∈ chartRing b_R ![1, qK] 1 := Subalgebra.algebraMap_mem _ (⟨fK, b_f⟩ : b_R)
      exact h
    · have h : aK ∈ chartRing b_R ![1, qK] 1 := Subalgebra.algebraMap_mem _ (⟨aK, b_a⟩ : b_R)
      exact h

theorem b_model : ∃ (U : Scheme.{0}) (q : U ⟶ Spec (CommRingCat.of b_R))
    (η : Spec (CommRingCat.of KK) ⟶ U) (d0 : Spec (CommRingCat.of A0) ⟶ U)
    (dp : Spec (CommRingCat.of Ap) ⟶ U), AlgebraicGeometry.IsIntegral U ∧ IsProper q ∧
      η ≫ q = Spec.map (CommRingCat.ofHom (algebraMap b_R KK)) ∧ IsChart η A0 d0 ∧
      IsChart η Ap dp ∧ ∀ x : U, x ∈ Set.range d0 ∨ x ∈ Set.range dp := by
  obtain ⟨U, q, η, d, h1, h2, -, h3, h4, h5⟩ :=
    model (R := b_R) (K := KK) (m := 1) Subtype.val_injective ![1, qK] (by
      intro i
      fin_cases i
      · simp
      · simpa using qK_ne)
  obtain ⟨d0, h0, hr0⟩ := b_chart_cast _ _ b_chart0 (d 0) (h4 0)
  obtain ⟨dp, hp, hrp⟩ := b_chart_cast _ _ b_chart1 (d 1) (h4 1)
  refine ⟨U, q, η, d0, dp, h1, h2, h3, h0, hp, fun x => ?_⟩
  obtain ⟨i, hi⟩ := h5 x
  rw [hr0, hrp]
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

theorem b_A0_loc {A : Subalgebra ℂ KK} {s : KK} (hq : qK ∈ loc A s) (hp : pK ∈ loc A s)
    (ha : aK ∈ loc A s) : A0 ≤ loc A s := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl) <;> assumption

theorem b_Ap_loc {A : Subalgebra ℂ KK} {s : KK} (hq : qK⁻¹ ∈ loc A s) (hp : fK ∈ loc A s)
    (ha : aK ∈ loc A s) : Ap ≤ loc A s := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl) <;> assumption

theorem b_f_eq : fK = -(qK * (pK * qK + aK)) := by unfold fK; ring

theorem b_A0_locu : A0 ≤ loc Ap qK⁻¹ :=
  b_A0_loc (by simpa using inv_mem_loc Ap qK⁻¹) (le_loc _ _ pK_mem_Ap.2) (le_loc _ _ aK_mem_Ap)
theorem b_Ap_locq : Ap ≤ loc A0 qK :=
  b_Ap_loc (inv_mem_loc A0 qK) (le_loc _ _ b_f0) (le_loc _ _ aK_mem_A0)

theorem b_L1 : A0 ≤ loc b_R pK := by
  refine b_A0_loc ?_ (le_loc _ _ b_p) (le_loc _ _ b_a)
  have := mul_mem (inv_mem_loc b_R pK) (le_loc b_R pK b_g)
  rwa [inv_mul_cancel_left₀ pK_ne] at this
theorem b_L2 : A0 ≤ loc b_R (pK * qK + aK) := by
  refine b_A0_loc ?_ (le_loc _ _ b_p) (le_loc _ _ b_a)
  have := mul_mem (neg_mem (le_loc b_R (pK * qK + aK) b_f)) (inv_mem_loc b_R (pK * qK + aK))
  rwa [b_f_eq, neg_neg, mul_inv_cancel_right₀ gK_ne] at this
theorem b_L3 : Ap ≤ loc b_R fK := by
  refine b_Ap_loc ?_ (le_loc _ _ b_f) (le_loc _ _ b_a)
  have := mul_mem (neg_mem (le_loc b_R fK (add_mem b_g b_a))) (inv_mem_loc b_R fK)
  convert this using 1
  rw [b_f_eq]
  have h1 : qK * pK + aK ≠ 0 := by rw [mul_comm]; exact gK_ne
  have h2 := qK_ne
  field_simp
theorem b_L4 : Ap ≤ loc b_R (pK * qK) := by
  refine b_Ap_loc ?_ (le_loc _ _ b_f) (le_loc _ _ b_a)
  have := mul_mem (le_loc b_R (pK * qK) b_p) (inv_mem_loc b_R (pK * qK))
  convert this using 1
  have := pK_ne
  have := qK_ne
  field_simp

section Iso
variable {U : Scheme.{0}} {q : U ⟶ Spec (CommRingCat.of b_R)} [IsSeparated q]
  {η : Spec (CommRingCat.of KK) ⟶ U} {d0 : Spec (CommRingCat.of A0) ⟶ U}
  {dp : Spec (CommRingCat.of Ap) ⟶ U}
  (hq : η ≫ q = Spec.map (CommRingCat.ofHom (algebraMap b_R KK))) (h0 : IsChart η A0 d0)
  (hp : IsChart η Ap dp) (hcov : ∀ x : U, x ∈ Set.range d0 ∨ x ∈ Set.range dp)
include hq h0 hp

theorem b_q_d0 (P : Spec (CommRingCat.of A0)) : q (d0 P) = b_incl b_R_le P := by
  rw [← b_chart_map b_R_le h0 q hq]; rfl
theorem b_q_dp (P : Spec (CommRingCat.of Ap)) : q (dp P) = b_incl b_R_le' P := by
  rw [← b_chart_map b_R_le' hp q hq]; rfl

theorem b_glue0 : b_incl b_A0_locu ≫ d0 = b_incl (le_loc Ap qK⁻¹) ≫ dp := by
  refine b_overlap_eq h0 hp q b_up (inv_ne_zero qK_ne) b_A0_locu ?_
  rw [b_chart_map b_R_le h0 q hq, b_chart_map b_R_le' hp q hq, b_incl_comp, b_incl_comp]
theorem b_gluep : b_incl b_Ap_locq ≫ dp = b_incl (le_loc A0 qK) ≫ d0 := by
  refine b_overlap_eq hp h0 q b_q0 qK_ne b_Ap_locq ?_
  rw [b_chart_map b_R_le h0 q hq, b_chart_map b_R_le' hp q hq, b_incl_comp, b_incl_comp]

include hcov
theorem b_U0 {s r : KK} (hs : s ∈ b_R) (hr : r ∈ Ap) (h : s = qK⁻¹ * r) (x : U)
    (hx : (⟨s, hs⟩ : b_R) ∉ (q x).asIdeal) : x ∈ Set.range d0 := by
  rcases hcov x with hx' | ⟨P, rfl⟩
  · exact hx'
  · rw [b_q_dp hq h0 hp] at hx
    refine b_overlap h0 hp q b_up (inv_ne_zero qK_ne) b_A0_locu ?_ P fun hu => hx ?_
    · rw [← Category.assoc, b_glue0 hq h0 hp, Category.assoc]
    · exact b_mem_mul b_R_le' hs b_up hr h P hu
theorem b_Up {s r : KK} (hs : s ∈ b_R) (hr : r ∈ A0) (h : s = qK * r) (x : U)
    (hx : (⟨s, hs⟩ : b_R) ∉ (q x).asIdeal) : x ∈ Set.range dp := by
  rcases hcov x with ⟨P, rfl⟩ | hx'
  · rw [b_q_d0 hq h0 hp] at hx
    refine b_overlap hp h0 q b_q0 qK_ne b_Ap_locq ?_ P fun hu => hx ?_
    · rw [← Category.assoc, b_gluep hq h0 hp, Category.assoc]
    · exact b_mem_mul b_R_le hs b_q0 hr h P hu
  · exact hx'

theorem b_iso_O : ∃ O : (Spec (CommRingCat.of b_R)).Opens,
    (∀ P : Spec (CommRingCat.of b_R), P ∈ O ↔ ¬ ((⟨pK, b_p⟩ : b_R) ∈ P.asIdeal ∧
      (⟨pK * qK, b_g⟩ : b_R) ∈ P.asIdeal ∧ (⟨fK, b_f⟩ : b_R) ∈ P.asIdeal ∧
      (⟨aK, b_a⟩ : b_R) ∈ P.asIdeal)) ∧ IsIso (q ∣_ O) := by
  have hq0 := qK_ne
  obtain ⟨D1, e1, i1⟩ := b_iso_at b_R_le h0 q hq b_p pK_ne b_L1
    (b_U0 hq h0 hp hcov b_p pK_mem_Ap.1 (by field_simp))
  obtain ⟨D2, e2, i2⟩ := b_iso_at b_R_le h0 q hq (add_mem b_g b_a) gK_ne b_L2
    (b_U0 hq h0 hp hcov (add_mem b_g b_a) (neg_mem b_fp) (by rw [b_f_eq]; field_simp))
  obtain ⟨D3, e3, i3⟩ := b_iso_at b_R_le' hp q hq b_f fK_ne b_L3
    (b_Up hq h0 hp hcov b_f (neg_mem (add_mem (mul_mem b_p0 b_q0) aK_mem_A0))
      (by rw [b_f_eq]; ring))
  obtain ⟨D4, e4, i4⟩ := b_iso_at b_R_le' hp q hq b_g (mul_ne_zero pK_ne qK_ne) b_L4
    (b_Up hq h0 hp hcov b_g b_p0 (by ring))
  refine ⟨⨆ i, ![D1, D2, D3, D4] i, fun P => ?_, b_iso_sup q _ ?_⟩
  · have m1 : P ∈ D1 ↔ _ := Set.ext_iff.mp e1 P
    have m2 : P ∈ D2 ↔ _ := Set.ext_iff.mp e2 P
    have m3 : P ∈ D3 ↔ _ := Set.ext_iff.mp e3 P
    have m4 : P ∈ D4 ↔ _ := Set.ext_iff.mp e4 P
    have h2 : (⟨pK * qK + aK, add_mem b_g b_a⟩ : b_R) = ⟨pK * qK, b_g⟩ + ⟨aK, b_a⟩ := rfl
    rw [TopologicalSpace.Opens.mem_iSup]
    simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, m1, m2, m3, m4]
    simp only [Set.mem_ofPred_eq, h2]
    constructor
    · rintro (h | h | h | h | ⟨i, -⟩) ⟨a1, a2, a3, a4⟩
      · exact h a1
      · exact h (add_mem a2 a4)
      · exact h a3
      · exact h a2
      · exact i.elim0
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨a1, a2, a3, a4, -⟩ := hn
      refine h ⟨a1, a4, a3, ?_⟩
      have := sub_mem a2 a4
      rwa [add_sub_cancel_left] at this
  · intro i
    fin_cases i
    · exact i1
    · exact i2
    · exact i3
    · exact i4
end Iso


/-- The function field of the contracted curve. -/
abbrev b_F : Type := FractionRing (Polynomial ℂ)
noncomputable def b_t : b_F := algebraMap (Polynomial ℂ) b_F Polynomial.X

theorem b_t_ne : b_t ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial ℂ) b_F (h.trans (map_zero _).symm))

theorem b_t_aeval (h : Polynomial ℂ) (h0 : Polynomial.aeval b_t h = 0) : h = 0 := by
  rw [b_t, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply] at h0
  exact IsFractionRing.injective (Polynomial ℂ) b_F (h0.trans (map_zero _).symm)

theorem b_t_inv (h : Polynomial ℂ) (h0 : Polynomial.aeval b_t⁻¹ h = 0) : h = 0 := by
  by_contra hh
  have h1 : IsAlgebraic ℂ b_t := IsAlgebraic.inv_iff.mp ⟨h, hh, h0⟩
  obtain ⟨p, hp, h2⟩ := h1
  exact hp (b_t_aeval p h2)

theorem b_hom (x : Fin 3 → KK) (h : AlgebraicIndependent ℂ x) {B : Type} [CommRing B] [Algebra ℂ B]
    (z : Fin 3 → B) (A : Subalgebra ℂ KK) (hA : A = Algebra.adjoin ℂ (Set.range x))
    (hx : ∀ i, x i ∈ A) : ∃ ρ : A →ₐ[ℂ] B, ∀ i, ρ ⟨x i, hx i⟩ = z i := by
  subst hA
  refine ⟨(MvPolynomial.aeval z).comp h.aevalEquiv.symm.toAlgHom, fun i => ?_⟩
  have h1 : h.aevalEquiv (MvPolynomial.X i) = ⟨x i, hx i⟩ := Subtype.ext (by simp)
  rw [← h1]
  simp

theorem b_ext {s : Set KK} {A : Subalgebra ℂ KK} (hA : A = Algebra.adjoin ℂ s) {B : Type}
    [CommRing B] [Algebra ℂ B] (φ ψ : A →ₐ[ℂ] B)
    (h : ∀ x (hx : x ∈ A), x ∈ s → φ ⟨x, hx⟩ = ψ ⟨x, hx⟩) : φ = ψ := by
  subst hA
  exact AlgHom.adjoin_ext fun x hx => h x _ hx

theorem b_top {x y z : KK} {A : Subalgebra ℂ KK} (hA : A = Algebra.adjoin ℂ {x, y, z})
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (w : A) :
    w ∈ Algebra.adjoin ℂ {(⟨x, hx⟩ : A), ⟨y, hy⟩, ⟨z, hz⟩} := by
  subst hA
  obtain ⟨w, hw⟩ := w
  induction hw using Algebra.adjoin_induction with
  | mem v hv =>
    rcases hv with rfl | rfl | rfl
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add v v' _ _ h h' => exact add_mem h h'
  | mul v v' _ _ h h' => exact mul_mem h h'

theorem b_rep {A : Type} [CommRing A] [Algebra ℂ A] {x y z : A}
    (htop : ∀ w : A, w ∈ Algebra.adjoin ℂ {x, y, z}) (I : Ideal A) (hy : y ∈ I) (hz : z ∈ I)
    (w : A) : ∃ h : Polynomial ℂ, w - Polynomial.aeval x h ∈ I := by
  refine Algebra.adjoin_induction (p := fun w _ => ∃ h : Polynomial ℂ, w - Polynomial.aeval x h ∈ I)
    ?_ ?_ ?_ ?_ (htop w)
  · rintro v (rfl | rfl | rfl)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨0, by simpa using hy⟩
    · exact ⟨0, by simpa using hz⟩
  · intro r
    exact ⟨Polynomial.C r, by simp⟩
  · rintro a b _ _ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    rw [map_add, show ∀ e f : A, a + b - (e + f) = (a - e) + (b - f) by intro e f; ring]
    exact add_mem hc hd
  · rintro a b _ _ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [map_mul, show ∀ e f : A, a * b - e * f = b * (a - e) + e * (b - f) by intro e f; ring]
    exact add_mem (I.mul_mem_left _ hc) (I.mul_mem_left _ hd)

theorem b_ker {A F : Type} [CommRing A] [Algebra ℂ A] [Field F] [Algebra ℂ F] {x y z : A}
    (htop : ∀ w : A, w ∈ Algebra.adjoin ℂ {x, y, z}) (ρ : A →ₐ[ℂ] F)
    (hx : ∀ h : Polynomial ℂ, Polynomial.aeval (ρ x) h = 0 → h = 0) (h1 : ρ y = 0) (h2 : ρ z = 0)
    (I : Ideal A) (hy : y ∈ I) (hz : z ∈ I) (w : A) (hw : ρ w = 0) : w ∈ I := by
  obtain ⟨h, hh⟩ := b_rep htop (I ⊓ RingHom.ker ρ) ⟨hy, h1⟩ ⟨hz, h2⟩ w
  have h3 : ρ (w - Polynomial.aeval x h) = 0 := hh.2
  rw [map_sub, hw, zero_sub, neg_eq_zero, ← Polynomial.aeval_algHom_apply] at h3
  have h4 := hh.1
  rwa [hx h h3, map_zero, sub_zero] at h4

theorem b_val {K F : Type} [Field K] [Algebra ℂ K] [Field F] [Algebra ℂ F] {q p a f : K}
    (hf : f = -(p * q ^ 2 + a * q)) {A : Subalgebra ℂ K} (hq : q ∈ A) (hp : p ∈ A) (ha : a ∈ A)
    (hg' : p * q ∈ A) (hf' : f ∈ A) (ρ : A →ₐ[ℂ] F) (h1 : ρ ⟨p, hp⟩ = 0) (h2 : ρ ⟨a, ha⟩ = 0) :
    ρ ⟨p * q, hg'⟩ = 0 ∧ ρ ⟨f, hf'⟩ = 0 := by
  subst hf
  constructor
  · change ρ (⟨p, hp⟩ * ⟨q, hq⟩) = 0
    rw [map_mul, h1, zero_mul]
  · change ρ (-(⟨p, hp⟩ * ⟨q, hq⟩ ^ 2 + ⟨a, ha⟩ * ⟨q, hq⟩)) = 0
    rw [map_neg, map_add, map_mul, map_mul, h1, h2]
    simp

theorem b_rho_gen {K F : Type} [Field K] [Algebra ℂ K] [Field F] [Algebra ℂ F] {q p a f : K}
    (hf : f = -(p * q ^ 2 + a * q)) (hq0 : q ≠ 0) {A B : Subalgebra ℂ K} (hq : q ∈ A) (hp : p ∈ A)
    (ha : a ∈ A) (hf' : f ∈ A) (hu : q⁻¹ ∈ B) (hfB : f ∈ B) (haB : a ∈ B) (hL : B ≤ loc A q)
    {t : F} (ht : t ≠ 0) (ρ0 : A →ₐ[ℂ] F) (h0 : ρ0 ⟨q, hq⟩ = t) (h1 : ρ0 ⟨p, hp⟩ = 0)
    (h2 : ρ0 ⟨a, ha⟩ = 0) : ∃ (ρp : B →ₐ[ℂ] F) (ρ' : loc A q →+* F),
    (ρp ⟨q⁻¹, hu⟩ = t⁻¹ ∧ ρp ⟨f, hfB⟩ = 0 ∧ ρp ⟨a, haB⟩ = 0) ∧
    ρ'.comp (Subalgebra.inclusion (le_loc A q)).toRingHom = ρ0.toRingHom ∧
    ρ'.comp (Subalgebra.inclusion hL).toRingHom = ρp.toRingHom := by
  let := (locHom A q).toAlgebra
  have := loc_isLocalization hq hq0
  have hun : IsUnit (ρ0.toRingHom ⟨q, hq⟩) := by
    change IsUnit (ρ0 ⟨q, hq⟩)
    rw [h0]
    exact IsUnit.mk0 _ ht
  let ρ' : loc A q →+* F := IsLocalization.Away.lift (S := loc A q) (⟨q, hq⟩ : A) hun
  have hρ : ∀ w : A, ρ' (locHom A q w) = ρ0 w := fun w =>
    IsLocalization.Away.lift_eq (S := loc A q) (⟨q, hq⟩ : A) hun w
  let ρp : B →ₐ[ℂ] F :=
    { ρ'.comp (Subalgebra.inclusion hL).toRingHom with
      commutes' := fun c => (hρ (algebraMap ℂ A c)).trans (ρ0.commutes c) }
  refine ⟨ρp, ρ', ⟨?_, ?_, ?_⟩, RingHom.ext hρ, rfl⟩
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← h0, ← hρ]
    change ρ' _ * ρ' _ = 1
    rw [← map_mul, ← map_one ρ']
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hq0)
  · exact (hρ ⟨f, hf'⟩).trans (b_val hf hq hp ha (mul_mem hp hq) hf' ρ0 h1 h2).2
  · exact (hρ ⟨a, ha⟩).trans h2

theorem b_hom0 {B : Type} [CommRing B] [Algebra ℂ B] (t : B) : ∃ ρ0 : A0 →ₐ[ℂ] B,
    ρ0 ⟨qK, b_q0⟩ = t ∧ ρ0 ⟨pK, b_p0⟩ = 0 ∧ ρ0 ⟨aK, aK_mem_A0⟩ = 0 := by
  obtain ⟨ρ0, h⟩ := b_hom ![qK, pK, aK] (indep_of_frac _ A0_frac') ![t, 0, 0] A0
    (by rw [range3]; rfl) (by
      intro i
      fin_cases i
      · exact b_q0
      · exact b_p0
      · exact aK_mem_A0)
  exact ⟨ρ0, h 0, h 1, h 2⟩

theorem b_eps : ∃ ε : b_R →ₐ[ℂ] ℂ, ε ⟨pK, b_p⟩ = 0 ∧ ε ⟨pK * qK, b_g⟩ = 0 ∧ ε ⟨fK, b_f⟩ = 0 ∧
    ε ⟨aK, b_a⟩ = 0 := by
  obtain ⟨ρ, -, h1, h2⟩ := b_hom0 (0 : ℂ)
  have h := b_val (f := fK) rfl b_q0 b_p0 aK_mem_A0 (mul_mem b_p0 b_q0) b_f0 ρ h1 h2
  exact ⟨ρ.comp (Subalgebra.inclusion b_R_le), h1, h.1, h.2, h2⟩

theorem b_eps_ker (ε : b_R →ₐ[ℂ] ℂ) (h : ε ⟨pK, b_p⟩ = 0 ∧ ε ⟨pK * qK, b_g⟩ = 0 ∧
    ε ⟨fK, b_f⟩ = 0 ∧ ε ⟨aK, b_a⟩ = 0) (I : Ideal b_R) (hI : (⟨pK, b_p⟩ : b_R) ∈ I ∧
      (⟨pK * qK, b_g⟩ : b_R) ∈ I ∧ (⟨fK, b_f⟩ : b_R) ∈ I ∧ (⟨aK, b_a⟩ : b_R) ∈ I) (w : b_R)
    (hw : ε w = 0) : w ∈ I := by
  have e : ∀ x, ε x = 0 → ((Algebra.ofId ℂ (b_R ⧸ I)).comp ε) x = 0 := fun x hx => by
    rw [AlgHom.comp_apply, hx, map_zero]
  have h1 : Ideal.Quotient.mkₐ ℂ I = (Algebra.ofId ℂ (b_R ⧸ I)).comp ε := by
    refine b_ext (A := b_R) (B := b_R ⧸ I) (s := {pK, pK * qK, fK, aK}) rfl _ _ ?_
    rintro x hx (rfl | rfl | rfl | rfl)
    · exact (Ideal.Quotient.eq_zero_iff_mem.mpr hI.1).trans (e _ h.1).symm
    · exact (Ideal.Quotient.eq_zero_iff_mem.mpr hI.2.1).trans (e _ h.2.1).symm
    · exact (Ideal.Quotient.eq_zero_iff_mem.mpr hI.2.2.1).trans (e _ h.2.2.1).symm
    · exact (Ideal.Quotient.eq_zero_iff_mem.mpr hI.2.2.2).trans (e _ h.2.2.2).symm
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun h1 w).trans (e w hw))

theorem b_rho_R (ρ0 : A0 →ₐ[ℂ] b_F) (hp : ρ0 ⟨pK, b_p0⟩ = 0) (ha : ρ0 ⟨aK, aK_mem_A0⟩ = 0)
    (ε : b_R →ₐ[ℂ] ℂ) (h : ε ⟨pK, b_p⟩ = 0 ∧ ε ⟨pK * qK, b_g⟩ = 0 ∧
    ε ⟨fK, b_f⟩ = 0 ∧ ε ⟨aK, b_a⟩ = 0) :
    ρ0.comp (Subalgebra.inclusion b_R_le) = (Algebra.ofId ℂ b_F).comp ε := by
  have e : ∀ x, ε x = 0 → ((Algebra.ofId ℂ b_F).comp ε) x = 0 := fun x hx => by
    rw [AlgHom.comp_apply, hx, map_zero]
  have h' := b_val (f := fK) rfl b_q0 b_p0 aK_mem_A0 (mul_mem b_p0 b_q0) b_f0 ρ0 hp ha
  refine b_ext (A := b_R) (s := {pK, pK * qK, fK, aK}) rfl _ _ ?_
  rintro x hx (rfl | rfl | rfl | rfl)
  · exact Eq.trans hp (e _ h.1).symm
  · exact Eq.trans h'.1 (e _ h.2.1).symm
  · exact Eq.trans h'.2 (e _ h.2.2.1).symm
  · exact Eq.trans ha (e _ h.2.2.2).symm

theorem b_range_image {S P : Scheme.{0}} (ξ : S ⟶ P) [QuasiCompact ξ] :
    Set.range ξ.imageι = closure (Set.range ξ) := by
  have h : Set.range ξ = ξ.imageι '' Set.range ξ.toImage := by
    conv_lhs => rw [← ξ.toImage_imageι]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [h, ξ.imageι.isClosedEmbedding.closure_image_eq, ξ.toImage.denseRange.closure_range,
    Set.image_univ]

theorem b_in_closure {A F : Type} [CommRing A] [Field F] (ρ : A →+* F) {U : Scheme.{0}}
    (d : Spec (CommRingCat.of A) ⟶ U) (P : Spec (CommRingCat.of A))
    (hP : ∀ w, ρ w = 0 → w ∈ P.asIdeal) :
    d P ∈ closure (Set.range (Spec.map (CommRingCat.ofHom ρ) ≫ d)) := by
  let z : PrimeSpectrum F := ⟨⊥, Ideal.isPrime_bot⟩
  let P0 : PrimeSpectrum A := PrimeSpectrum.comap ρ z
  have h1 : P0 ⤳ (P : PrimeSpectrum A) := (PrimeSpectrum.le_iff_specializes _ _).mp fun w hw => hP w hw
  have h2 : d P0 ⤳ d P := h1.map d.continuous
  refine closure_mono ?_ h2.mem_closure
  rintro _ rfl
  exact ⟨z, rfl⟩


theorem b_open {X U : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral U]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (πU : U ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π]
    [IsSeparated πU] {η : Spec (CommRingCat.of KK) ⟶ X} {ηU : Spec (CommRingCat.of KK) ⟶ U}
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)))
    (hηU : ηU ≫ πU = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)))
    {d0 : Spec (CommRingCat.of A0) ⟶ X} {dp : Spec (CommRingCat.of Ap) ⟶ X}
    {e0 : Spec (CommRingCat.of A0) ⟶ U} {ep : Spec (CommRingCat.of Ap) ⟶ U}
    (h0 : IsChart η A0 d0) (hp : IsChart η Ap dp) (k0 : IsChart ηU A0 e0) (kp : IsChart ηU Ap ep)
    (hcov : ∀ x : U, x ∈ Set.range e0 ∨ x ∈ Set.range ep) :
    ∃ i : U ⟶ X, IsOpenImmersion i ∧ i ≫ π = πU ∧ (∀ P, i (e0 P) = d0 P) ∧
      ∀ P, i (ep P) = dp P := by
  let A : Bool → Subalgebra ℂ KK := fun b => match b with
    | true => A0
    | false => Ap
  let D : (b : Bool) → Spec (CommRingCat.of (A b)) ⟶ X := fun b => match b with
    | true => d0
    | false => dp
  let E : (b : Bool) → Spec (CommRingCat.of (A b)) ⟶ U := fun b => match b with
    | true => e0
    | false => ep
  obtain ⟨O, φ, h1, h2, h3, h4⟩ := partialMap π πU η ηU hη hηU AlgEquiv.refl A A
    (fun i => (Subalgebra.map_id (A i)).symm)
    (fun i => match i with
      | true => A0_frac
      | false => Ap_frac) D E
    (fun i => match i with
      | true => h0
      | false => hp)
    (fun i => match i with
      | true => k0
      | false => kp)
  have hO : O = ⊤ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [h3]
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    rcases hcov x with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  subst hO
  have h5 : ∀ x : U, (⊤ : U.Opens).ι (U.topIso.inv x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, Scheme.toIso_inv_ι]
    rfl
  refine ⟨U.topIso.inv ≫ φ, inferInstance, ?_, fun P => ?_, fun P => ?_⟩
  · rw [Category.assoc, h2, ← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]
  · rw [Scheme.Hom.comp_apply]
    exact h4 true P P _ (h5 _) fun a => Iff.rfl
  · rw [Scheme.Hom.comp_apply]
    exact h4 false P P _ (h5 _) fun a => Iff.rfl


theorem b_ext_spec {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ K} {B : Type} [CommRing B]
    (f g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B))
    (h : Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ g) : f = g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h2 := Spec.map_injective h
  congr 1
  ext x
  have h3 := congrArg (fun f => f.hom x) h2
  exact h3

theorem b_line_two : Nontrivial (Spec (CommRingCat.of (Polynomial ℂ))) := by
  have h : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let P : PrimeSpectrum (Polynomial ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  let Q : PrimeSpectrum (Polynomial ℂ) := ⟨_, h⟩
  refine ⟨⟨P, Q, fun hPQ => ?_⟩⟩
  have h1 : (⊥ : Ideal (Polynomial ℂ)) = Ideal.span {Polynomial.X} :=
    congrArg PrimeSpectrum.asIdeal hPQ
  have h2 : (Polynomial.X : Polynomial ℂ) ∈ (⊥ : Ideal (Polynomial ℂ)) := by
    rw [h1]
    exact Ideal.mem_span_singleton_self _
  exact Polynomial.X_ne_zero ((Submodule.mem_bot _).mp h2)

theorem b_birational {F : Type} [Field F] [Algebra ℂ F] {C : Scheme.{0}}
    (πC : C ⟶ Spec (CommRingCat.of ℂ)) (η : Spec (CommRingCat.of F) ⟶ C) [IsDominant η]
    (hη : η ≫ πC = Spec.map (CommRingCat.ofHom (algebraMap ℂ F))) {A : Subalgebra ℂ F}
    {d : Spec (CommRingCat.of A) ⟶ C} (hd : IsChart η A d) (ψ : Polynomial ℂ →ₐ[ℂ] A)
    (hψ : Function.Bijective ψ) :
    Scheme.BirationalOver πC (affineLineMap ℂ) ∧ Nontrivial C := by
  have := hd.1
  have h1 : IsIso (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
    have : IsIso (CommRingCat.ofHom ψ.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr hψ
    infer_instance
  have h2 : IsDominant d := by
    have : IsDominant (Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ d) := by
      rw [hd.2]; infer_instance
    exact IsDominant.of_comp (Spec.map (CommRingCat.ofHom A.val.toRingHom)) d
  have h3 : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ affineLineMap ℂ = d ≫ πC := by
    apply b_ext_spec
    rw [← Category.assoc _ d, hd.2, hη, affineLineMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext c
    exact congrArg Subtype.val (ψ.commutes c)
  refine ⟨(d.birationalOver πC _ rfl).symm.trans
    ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).birationalOver _ _ h3), ?_⟩
  have s1 : Function.Surjective (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
    (Spec.map (CommRingCat.ofHom ψ.toRingHom)).surjective
  have := b_line_two
  have n1 : Nontrivial (Spec (CommRingCat.of A)) := s1.nontrivial
  exact d.isOpenEmbedding.injective.nontrivial

theorem b_psi {A F : Type} [CommRing A] [Algebra ℂ A] [Field F] [Algebra ℂ F] {x y z : A}
    (htop : ∀ w : A, w ∈ Algebra.adjoin ℂ {x, y, z}) (ρ : A →ₐ[ℂ] F)
    (hx : ∀ h : Polynomial ℂ, Polynomial.aeval (ρ x) h = 0 → h = 0) (h1 : ρ y = 0) (h2 : ρ z = 0) :
    ∃ ψ : Polynomial ℂ →ₐ[ℂ] ρ.range, Function.Bijective ψ := by
  let ψ : Polynomial ℂ →ₐ[ℂ] ρ.range := Polynomial.aeval ⟨ρ x, x, rfl⟩
  have hψ : ∀ h, (ψ h : F) = Polynomial.aeval (ρ x) h := fun h =>
    (Polynomial.aeval_algHom_apply ρ.range.val _ h).symm
  refine ⟨ψ, (injective_iff_map_eq_zero ψ).mpr fun h hh => hx h ?_, ?_⟩
  · rw [← hψ, hh]
    rfl
  · rintro ⟨_, w, rfl⟩
    obtain ⟨h, hh⟩ := b_rep htop (RingHom.ker ρ) h1 h2 w
    refine ⟨h, Subtype.ext ?_⟩
    have h3 : ρ (w - Polynomial.aeval x h) = 0 := hh
    rw [map_sub, sub_eq_zero, ← Polynomial.aeval_algHom_apply] at h3
    rw [hψ]
    exact h3.symm

/-- The structure map of the cone. -/
noncomputable def b_v : Spec (CommRingCat.of b_R) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ b_R))

theorem b_sec {R : Type} [CommRing R] [Algebra ℂ R] (ε : R →ₐ[ℂ] ℂ) :
    Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      𝟙 _ := by
  have h : CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom ε.toRingHom = 𝟙 _ := by
    ext c
    exact ε.commutes c
  rw [← Spec.map_comp, h, Spec.map_id]

theorem b_factor {R A F : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] [Field F]
    [Algebra ℂ F] (j : R →ₐ[ℂ] A) (ρ : A →ₐ[ℂ] F) (ε : R →ₐ[ℂ] ℂ)
    (h : ρ.comp j = (Algebra.ofId ℂ F).comp ε) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.map (CommRingCat.ofHom j.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ F)) ≫ Spec.map (CommRingCat.ofHom ε.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact DFunLike.congr_fun h x

theorem b_mem_incl {K : Type} [Field K] [Algebra ℂ K] {R A : Subalgebra ℂ K} (h : R ≤ A) {x : K}
    (hx : x ∈ R) (hx' : x ∈ A) (P : Spec (CommRingCat.of A)) :
    (⟨x, hx⟩ : R) ∈ (b_incl h P).asIdeal ↔ (⟨x, hx'⟩ : A) ∈ P.asIdeal := Iff.rfl

theorem b_xi {K F : Type} [Field K] [Algebra ℂ K] [Field F] [Algebra ℂ F] {A B L : Subalgebra ℂ K}
    (hA : A ≤ L) (hB : B ≤ L) (ρ0 : A →ₐ[ℂ] F) (ρp : B →ₐ[ℂ] F) (ρ' : L →+* F)
    (e1 : ρ'.comp (Subalgebra.inclusion hA).toRingHom = ρ0.toRingHom)
    (e2 : ρ'.comp (Subalgebra.inclusion hB).toRingHom = ρp.toRingHom) {U : Scheme.{0}}
    (d0 : Spec (CommRingCat.of A) ⟶ U) (dp : Spec (CommRingCat.of B) ⟶ U)
    (h : b_incl hB ≫ dp = b_incl hA ≫ d0) :
    Spec.map (CommRingCat.ofHom ρ0.toRingHom) ≫ d0 =
      Spec.map (CommRingCat.ofHom ρp.toRingHom) ≫ dp := by
  rw [← e1, ← e2, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp,
    Spec.map_comp, Category.assoc, Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom ρ') ≫ ·) h.symm

theorem b_factor' {K F : Type} [Field K] [Algebra ℂ K] [Field F] [Algebra ℂ F]
    {R A : Subalgebra ℂ K} (j : R ≤ A) (ρ : A →ₐ[ℂ] F) (ε : R →ₐ[ℂ] ℂ)
    (h : ρ.comp (Subalgebra.inclusion j) = (Algebra.ofId ℂ F).comp ε) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ b_incl j =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ F)) ≫ Spec.map (CommRingCat.ofHom ε.toRingHom) :=
  b_factor (Subalgebra.inclusion j) ρ ε h

theorem b_pt {R : Type} [CommRing R] [Algebra ℂ R] (ε : R →ₐ[ℂ] ℂ) (t : Spec (CommRingCat.of ℂ))
    (w : R) (hw : ε w = 0) :
    w ∈ (Spec.map (CommRingCat.ofHom ε.toRingHom) t).asIdeal := by
  change ε w ∈ t.asIdeal
  rw [hw]
  exact zero_mem _

theorem b_im_chart {A F : Type} [CommRing A] [Algebra ℂ A] [Field F] [Algebra ℂ F] {U : Scheme.{0}}
    (ρ : A →ₐ[ℂ] F) (d0 : Spec (CommRingCat.of A) ⟶ U) [IsOpenImmersion d0]
    (ξ : Spec (CommRingCat.of F) ⟶ U)
    (hξ : ξ = Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ d0) :
    ∃ d : Spec (CommRingCat.of ρ.range) ⟶ ξ.image, IsChart ξ.toImage ρ.range d := by
  obtain ⟨d, hd, -⟩ := h2_chart (R := ℂ) ξ d0 ρ.toRingHom hξ.symm ρ.range
    ρ.rangeRestrict.toRingHom ρ.rangeRestrict_surjective rfl
  exact ⟨d, hd⟩

theorem b_in_cl {A F : Type} [CommRing A] [Algebra ℂ A] [Field F] [Algebra ℂ F] {x y z : A}
    (htop : ∀ w : A, w ∈ Algebra.adjoin ℂ {x, y, z}) (ρ : A →ₐ[ℂ] F)
    (hx : ∀ h : Polynomial ℂ, Polynomial.aeval (ρ x) h = 0 → h = 0) (h1 : ρ y = 0) (h2 : ρ z = 0)
    {U : Scheme.{0}} (d : Spec (CommRingCat.of A) ⟶ U) (P : Spec (CommRingCat.of A))
    (hy : y ∈ P.asIdeal) (hz : z ∈ P.asIdeal) :
    d P ∈ closure (Set.range (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ d)) :=
  b_in_closure ρ.toRingHom d P (b_ker htop ρ hx h1 h2 P.asIdeal hy hz)

theorem b_curve {U : Scheme.{0}} {q : U ⟶ Spec (CommRingCat.of b_R)}
    [IsProper q] {η : Spec (CommRingCat.of KK) ⟶ U} {d0 : Spec (CommRingCat.of A0) ⟶ U}
    {dp : Spec (CommRingCat.of Ap) ⟶ U}
    (hq : η ≫ q = Spec.map (CommRingCat.ofHom (algebraMap b_R KK))) (h0 : IsChart η A0 d0)
    (hp : IsChart η Ap dp) (hcov : ∀ x : U, x ∈ Set.range d0 ∨ x ∈ Set.range dp) :
    ∃ (C : Scheme.{0}) (c : C ⟶ U), AlgebraicGeometry.IsIntegral C ∧ IsClosedImmersion c ∧
      IsProper (c ≫ q ≫ b_v) ∧ Scheme.BirationalOver (c ≫ q ≫ b_v) (affineLineMap ℂ) ∧
      Nontrivial C ∧ ∀ x : U, x ∈ Set.range c ↔ ((⟨pK, b_p⟩ : b_R) ∈ (q x).asIdeal ∧
      (⟨pK * qK, b_g⟩ : b_R) ∈ (q x).asIdeal ∧ (⟨fK, b_f⟩ : b_R) ∈ (q x).asIdeal ∧
      (⟨aK, b_a⟩ : b_R) ∈ (q x).asIdeal) := by
  obtain ⟨ρ0, r0, r1, r2⟩ := b_hom0 b_t
  obtain ⟨ρp, ρ', ⟨s0, s1, s2⟩, e1, e2⟩ := b_rho_gen (f := fK) rfl qK_ne b_q0 b_p0 aK_mem_A0 b_f0
    b_up b_fp aK_mem_Ap b_Ap_locq b_t_ne ρ0 r0 r1 r2
  obtain ⟨ε, hε⟩ := b_eps
  have hR := b_rho_R ρ0 r1 r2 ε hε
  obtain ⟨ξ, hξ0⟩ : ∃ ξ, ξ = Spec.map (CommRingCat.ofHom ρ0.toRingHom) ≫ d0 := ⟨_, rfl⟩
  have hξ : ξ = Spec.map (CommRingCat.ofHom ρp.toRingHom) ≫ dp := by
    rw [hξ0]
    exact b_xi _ _ ρ0 ρp ρ' e1 e2 d0 dp (b_gluep hq h0 hp)
  have qc : QuasiCompact ξ := h2_quasiCompact ξ
  have hC := h2_image_integral ξ
  obtain ⟨E, hE⟩ : ∃ E, E = Spec.map (CommRingCat.ofHom ε.toRingHom) := ⟨_, rfl⟩
  have hEv : E ≫ b_v = 𝟙 _ := by rw [hE]; exact b_sec ε
  have hξq : ξ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap ℂ b_F)) ≫ E := by
    rw [hξ0, Category.assoc, b_chart_map b_R_le h0 q hq, hE]
    exact b_factor' b_R_le ρ0 ε hR
  have hξv : ξ ≫ q ≫ b_v = Spec.map (CommRingCat.ofHom (algebraMap ℂ b_F)) := by
    rw [← Category.assoc, hξq, Category.assoc, hEv, Category.comp_id]
  have ht : ξ.toImage ≫ ξ.imageι = ξ := ξ.toImage_imageι
  have hsv : IsSeparated b_v := by unfold b_v; infer_instance
  have hsE : IsSeparated E := by rw [hE]; infer_instance
  have hη : ξ.toImage ≫ ξ.imageι ≫ q ≫ b_v =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ b_F)) := by
    rw [← Category.assoc, ht, hξv]
  have key : ξ.imageι ≫ q = (ξ.imageι ≫ q ≫ b_v) ≫ E := by
    refine ext_of_isDominant_of_isSeparated b_v ?_ ξ.toImage ?_
    · simp only [Category.assoc, hEv, Category.comp_id]
    · rw [← Category.assoc, ht, hξq, ← Category.assoc, hη]
  have hprop : IsProper (ξ.imageι ≫ q ≫ b_v) := by
    have h : IsProper ((ξ.imageι ≫ q ≫ b_v) ≫ E) := by rw [← key]; infer_instance
    exact IsProper.of_comp _ E
  have := h0.1
  obtain ⟨d, hd⟩ := b_im_chart ρ0 d0 ξ hξ0
  have htop := b_top (A := A0) rfl b_q0 b_p0 aK_mem_A0
  have hx0 : ∀ h : Polynomial ℂ, Polynomial.aeval (ρ0 ⟨qK, b_q0⟩) h = 0 → h = 0 := by
    rw [r0]; exact b_t_aeval
  obtain ⟨ψ, hψ⟩ := b_psi htop ρ0 hx0 r1 r2
  obtain ⟨hb, hn⟩ := b_birational (ξ.imageι ≫ q ≫ b_v) ξ.toImage hη hd ψ hψ
  refine ⟨ξ.image, ξ.imageι, hC, inferInstance, hprop, hb, hn, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    have h1 : q (ξ.imageι z) = E ((ξ.imageι ≫ q ≫ b_v) z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← key]
    have k : ∀ w : b_R, ε w = 0 → w ∈ (E ((ξ.imageι ≫ q ≫ b_v) z)).asIdeal := by
      intro w hw
      generalize (ξ.imageι ≫ q ≫ b_v) z = t
      rw [hE]
      exact b_pt ε t w hw
    rw [h1]
    exact ⟨k _ hε.1, k _ hε.2.1, k _ hε.2.2.1, k _ hε.2.2.2⟩
  · rintro ⟨i1, i2, i3, i4⟩
    rw [b_range_image]
    rcases hcov x with ⟨P, rfl⟩ | ⟨P, rfl⟩
    · rw [b_q_d0 hq h0 hp] at i1 i4
      rw [hξ0]
      exact b_in_cl htop ρ0 hx0 r1 r2 d0 P ((b_mem_incl _ _ _ P).mp i1) ((b_mem_incl _ _ _ P).mp i4)
    · rw [b_q_dp hq h0 hp] at i3 i4
      rw [hξ]
      refine b_in_cl (b_top (A := Ap) rfl b_up b_fp aK_mem_Ap) ρp ?_ s1 s2 dp P
        ((b_mem_incl _ _ _ P).mp i3) ((b_mem_incl _ _ _ P).mp i4)
      rw [s0]
      exact b_t_inv


theorem b_ft (R : Type) [CommRing R] [Algebra ℂ R] [h : Algebra.FiniteType ℂ R] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    ((RingHom.finiteType_algebraMap (A := ℂ) (B := R)).mpr h)

theorem b_R_ft : Algebra.FiniteType ℂ b_R := by
  refine Subalgebra.fg_iff_finiteType _ |>.mp ?_
  have := Subalgebra.fg_adjoin_finset (R := ℂ) ({pK, pK * qK, fK, aK} : Finset KK)
  rw [show b_R = Algebra.adjoin ℂ (({pK, pK * qK, fK, aK} : Finset KK) : Set KK) by
    rw [b_R]; congr 1; simp]
  exact this

theorem b_ker_max {R : Type} [CommRing R] [Algebra ℂ R] (ε : R →ₐ[ℂ] ℂ) :
    ∃ y : PrimeSpectrum R, y.asIdeal.IsMaximal ∧ ∀ w, w ∈ y.asIdeal ↔ ε w = 0 := by
  have hmax : (RingHom.ker ε.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun z => ⟨algebraMap ℂ R z, ε.commutes z⟩
  exact ⟨⟨_, hmax.isPrime⟩, hmax, fun w => Iff.rfl⟩

theorem b_zero {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} {x : K} (hx : x ∈ R)
    (h : (⟨x, hx⟩ : R) = 0) : x = 0 := congrArg Subtype.val h

theorem b_tower {K : Type} [Field K] [Algebra ℂ K] (R : Subalgebra ℂ K) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
  rw [← Spec.map_comp]
  rfl

/-- T3: the first contractible curve. -/
theorem baseDatum {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral X] [IsSeparated π] (η : Spec (CommRingCat.of KK) ⟶ X)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)))
    (d0 : Spec (CommRingCat.of A0) ⟶ X) (dp : Spec (CommRingCat.of Ap) ⟶ X)
    (h0 : IsChart η A0 d0) (hp : IsChart η Ap dp) :
    ∃ S : Set X, Nonempty (Datum π S) ∧ ∀ x ∈ S,
      (∃ P : Spec (CommRingCat.of A0), (⟨aK, aK_mem_A0⟩ : A0) ∈ P.asIdeal ∧ d0 P = x) ∨
      (∃ P : Spec (CommRingCat.of Ap), (⟨aK, aK_mem_Ap⟩ : Ap) ∈ P.asIdeal ∧ dp P = x) := by
  obtain ⟨U, q, ηU, e0, ep, hU, hqp, hq, k0, kp, hcov⟩ := b_model
  have hsv : IsSeparated b_v := by unfold b_v; infer_instance
  have hηU : ηU ≫ q ≫ b_v = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)) := by
    rw [← Category.assoc, hq]
    exact b_tower b_R
  obtain ⟨i, hi, hiπ, hi0, hip⟩ := b_open π (q ≫ b_v) hη hηU h0 hp k0 kp hcov
  obtain ⟨C, c, c1, c2, c3, c4, c5, c6⟩ := b_curve hq k0 kp hcov
  obtain ⟨O, hO, hiso⟩ := b_iso_O hq k0 kp hcov
  obtain ⟨ε, hε⟩ := b_eps
  obtain ⟨y, hmax, hy0⟩ := b_ker_max ε
  have hy : ∀ P : PrimeSpectrum b_R, P = y ↔ ((⟨pK, b_p⟩ : b_R) ∈ P.asIdeal ∧
      (⟨pK * qK, b_g⟩ : b_R) ∈ P.asIdeal ∧ (⟨fK, b_f⟩ : b_R) ∈ P.asIdeal ∧
      (⟨aK, b_a⟩ : b_R) ∈ P.asIdeal) := by
    intro P
    constructor
    · rintro rfl
      exact ⟨(hy0 _).mpr hε.1, (hy0 _).mpr hε.2.1, (hy0 _).mpr hε.2.2.1, (hy0 _).mpr hε.2.2.2⟩
    · intro h
      refine PrimeSpectrum.ext ?_
      exact (hmax.eq_of_le P.isPrime.ne_top fun w hw =>
        b_eps_ker ε hε P.asIdeal h w ((hy0 w).mp hw)).symm
  have hOy : (O : Set (Spec (CommRingCat.of b_R))) = {y}ᶜ := by
    ext P
    exact (hO P).trans (not_congr (hy P)).symm
  have hcl := b_R_closed
  have hft := b_R_ft
  refine ⟨Set.range (c ≫ i), ⟨{
    U := U
    V := Spec (CommRingCat.of b_R)
    C := C
    i := i
    q := q
    v := b_v
    c := c
    y := y
    hi := hi
    hq := hqp
    hsep := hsv
    hft := b_ft b_R
    comm := hiπ.symm
    hV := b_spec_normal b_R
    hy := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr hmax
    fib := Set.ext fun x => (hy (q x)).trans (c6 x).symm
    hC := c1
    hc := c2
    hCp := by rw [hiπ]; exact c3
    hCb := by rw [hiπ]; exact c4
    two := c5
    iso := ⟨O, hOy, hiso⟩
    ne := ?_
    hS := rfl }⟩, ?_⟩
  · refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum b_R), fun h => ?_⟩
    have h1 := ((hy _).mp h).1
    exact pK_ne (b_zero b_p ((Submodule.mem_bot _).mp h1))
  · rintro x ⟨z, rfl⟩
    have h1 := (c6 (c z)).mp ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    rcases hcov (c z) with ⟨P, hP⟩ | ⟨P, hP⟩
    · rw [← hP, b_q_d0 hq k0 kp] at h1
      exact Or.inl ⟨P, (b_mem_incl _ _ _ P).mp h1.2.2.2, by rw [← hP, hi0]⟩
    · rw [← hP, b_q_dp hq k0 kp] at h1
      exact Or.inr ⟨P, (b_mem_incl _ _ _ P).mp h1.2.2.2, by rw [← hP, hip]⟩



/-! Normalization of the chart rings. -/

section NAlg
variable {K : Type} [Field K] [Algebra ℂ K]

/-- The integral closure in `K` of a subalgebra. -/
noncomputable def n_B (A : Subalgebra ℂ K) : Subalgebra ℂ K :=
  (integralClosure A K).restrictScalars ℂ

theorem n_mem {A : Subalgebra ℂ K} {x : K} : x ∈ n_B A ↔ IsIntegral A x := Iff.rfl

theorem n_le (A : Subalgebra ℂ K) : A ≤ n_B A := fun x hx =>
  n_mem.2 (isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩))

theorem n_top {A B : Subalgebra ℂ K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) :
    IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  exact hx.tower_top

theorem n_closed (A : Subalgebra ℂ K) [IsFractionRing A K] : IsIntegrallyClosed (n_B A) := by
  have := frac_of_le (n_le A)
  refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
  have h : IsIntegral (integralClosure A K) x := hx
  exact ⟨⟨x, n_mem.2 (isIntegral_trans x h)⟩, rfl⟩

theorem n_fg (A : Subalgebra ℂ K) (hA : A.FG) [IsFractionRing A K] : (n_B A).FG := by
  have : Algebra.FiniteType ℂ A := A.fg_iff_finiteType.1 hA
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let T := MvPolynomial (Fin s) ℂ
  let _ : Algebra T A := g.toRingHom.toAlgebra
  have : Module.Finite T A := hfin
  let _ : Algebra T K := ((algebraMap A K).comp g.toRingHom).toAlgebra
  have : IsScalarTower T A K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℂ T K := IsScalarTower.of_algebraMap_eq fun c =>
    (congrArg (algebraMap A K) (g.commutes c)).symm
  have : FaithfulSMul T A := (faithfulSMul_iff_algebraMap_injective T A).2 hg
  have : FaithfulSMul T K :=
    (faithfulSMul_iff_algebraMap_injective T K).2 (Subtype.val_injective.comp hg)
  let F := FractionRing T
  let _ : Algebra F K := FractionRing.liftAlgebra T K
  have : IsScalarTower T F K := FractionRing.isScalarTower_liftAlgebra T K
  have : Module.Finite F K := Module.Finite.of_isLocalization T A (nonZeroDivisors T)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have : Module.Finite T (integralClosure T K) := IsIntegralClosure.finite T F K _
  have : Algebra.FiniteType ℂ (integralClosure T K) := Algebra.FiniteType.trans (S := T)
    inferInstance inferInstance
  have h := this.out.map (IsScalarTower.toAlgHom ℂ (integralClosure T K) K)
  convert h
  ext x
  rw [n_mem]
  constructor
  · intro hx
    exact ⟨⟨x, isIntegral_trans (R := T) (A := A) x hx⟩, trivial, rfl⟩
  · rintro ⟨y, -, rfl⟩
    exact y.2.tower_top

theorem n_shift {A B : Subalgebra ℂ K} {y : K} (hy : y ∈ A) (hy0 : y ≠ 0) (hB : B ≤ loc A y)
    {x : K} (hx : IsIntegral B x) : ∃ n₀, ∀ n ≥ n₀, y ^ n * x ∈ n_B A := by
  have h1 := n_top hB hx
  let _ := (locHom A y).toAlgebra
  have := loc_isLocalization hy hy0
  have : IsScalarTower A (loc A y) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨⟨_, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨y, hy⟩ : A)) x h1
  have hm' : y ^ n * x ∈ n_B A := hm
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show y ^ (n + l) * x = y ^ l * (y ^ n * x) by ring]
  exact mul_mem (pow_mem (n_le A hy) l) hm'

omit [Field K] [Algebra ℂ K] in
theorem n_enum {F : Set K} (hF : F.Finite) (hne : F.Nonempty) :
    ∃ (M : ℕ) (ψ : Fin (M + 1) → K), Set.range ψ = F := by
  classical
  obtain ⟨F, rfl⟩ := hF.exists_finset_coe
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hne).ne'
  refine ⟨M, fun k => (F.equivFinOfCardEq hM).symm k, ?_⟩
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ((F.equivFinOfCardEq hM).symm k).2
  · intro hx
    exact ⟨F.equivFinOfCardEq hM ⟨x, hx⟩, by simp⟩

theorem n_gen {m : ℕ} (φ : Fin (m + 1) → K) (i j : Fin (m + 1)) : φ j / φ i ∈ chartRing ℂ φ i :=
  Algebra.subset_adjoin ⟨j, rfl⟩

theorem n_chart_le {m : ℕ} (φ : Fin (m + 1) → K) (hφ : ∀ i, φ i ≠ 0) (i j : Fin (m + 1)) :
    chartRing ℂ φ i ≤ loc (chartRing ℂ φ j) (φ i / φ j) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  have h : φ k / φ i = φ k / φ j * (φ i / φ j)⁻¹ := by
    have := hφ i
    have := hφ j
    field_simp
  change φ k / φ i ∈ _
  rw [h]
  exact mul_mem (le_loc _ _ (n_gen φ j k)) (inv_mem_loc _ _)

theorem n_alg {m : ℕ} (φ : Fin (m + 1) → K) (hφ : ∀ i, φ i ≠ 0)
    (hfr : ∀ i, IsFractionRing (chartRing ℂ φ i) K) :
    ∃ (M : ℕ) (ψ : Fin (M + 1) → K) (t : Fin (m + 1) → Fin (M + 1)), (∀ s, ψ s ≠ 0) ∧
      ∀ i, chartRing ℂ ψ (t i) = n_B (chartRing ℂ φ i) := by
  have hfg : ∀ i, ∃ G : Set K, G.Finite ∧ Algebra.adjoin ℂ G = n_B (chartRing ℂ φ i) := by
    intro i
    have := hfr i
    exact Subalgebra.fg_def.1 (n_fg _ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩))
  choose G hG hGa using hfg
  have hGm : ∀ i, ∀ x ∈ insert 1 (G i), IsIntegral (chartRing ℂ φ i) x := by
    rintro i x (rfl | hx)
    · exact isIntegral_one
    · rw [← n_mem, ← hGa]
      exact Algebra.subset_adjoin hx
  have hev : ∀ᶠ n in Filter.atTop, ∀ i j, ∀ x ∈ insert 1 (G i),
      (φ i / φ j) ^ n * x ∈ n_B (chartRing ℂ φ j) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (Filter.eventually_all_finite ((hG i).insert 1)).2 fun x hx => ?_
    obtain ⟨n₀, h⟩ := n_shift (n_gen φ j i) (div_ne_zero (hφ i) (hφ j)) (n_chart_le φ hφ i j)
      (hGm i x hx)
    exact Filter.eventually_atTop.2 ⟨n₀, h⟩
  obtain ⟨N, hN⟩ := hev.exists
  let Ψ : Set K := (⋃ i, (fun x => φ i ^ N * x) '' insert 1 (G i)) \ {0}
  have hΨ : Ψ.Finite := (Set.finite_iUnion fun i => ((hG i).insert 1).image _).subset
    Set.sdiff_subset
  have hmem : ∀ i, φ i ^ N ∈ Ψ := fun i =>
    ⟨Set.mem_iUnion.2 ⟨i, 1, Set.mem_insert _ _, mul_one _⟩, pow_ne_zero N (hφ i)⟩
  obtain ⟨M, ψ, hψ⟩ := n_enum hΨ ⟨_, hmem 0⟩
  have ht : ∀ i, ∃ s, ψ s = φ i ^ N := fun i => by
    have := hmem i
    rwa [← hψ] at this
  choose t ht using ht
  refine ⟨M, ψ, t, fun s => ?_, fun i => le_antisymm ?_ ?_⟩
  · have : ψ s ∈ Ψ := hψ ▸ Set.mem_range_self s
    exact this.2
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨s, rfl⟩
    have : ψ s ∈ Ψ := hψ ▸ Set.mem_range_self s
    obtain ⟨k, x, hx, hxs⟩ := Set.mem_iUnion.1 this.1
    have h := hN k i x hx
    change ψ s / ψ (t i) ∈ _
    have e : φ k ^ N * x / φ i ^ N = (φ k / φ i) ^ N * x := by
      rw [div_pow]
      ring
    rw [ht, ← hxs]
    change φ k ^ N * x / φ i ^ N ∈ _
    rw [e]
    exact h
  · rw [← hGa]
    refine Algebra.adjoin_le fun x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    · have h : φ i ^ N * x ∈ Ψ := ⟨Set.mem_iUnion.2 ⟨i, x, Set.mem_insert_of_mem _ hx, rfl⟩,
        mul_ne_zero (pow_ne_zero N (hφ i)) hx0⟩
      rw [← hψ] at h
      obtain ⟨s, hs⟩ := h
      have h2 := n_gen ψ (t i) s
      rwa [ht, hs, mul_div_cancel_left₀ _ (pow_ne_zero N (hφ i))] at h2

/-- Every prime of a chart avoids the coordinate of a normalized chart. -/
theorem n_val {m M : ℕ} (φ : Fin (m + 1) → K) (ψ : Fin (M + 1) → K)
    (hψ : ∀ s, ψ s ≠ 0) (t : Fin (m + 1) → Fin (M + 1))
    (h : ∀ i, chartRing ℂ ψ (t i) = n_B (chartRing ℂ φ i)) (s : Fin (M + 1))
    (P : Ideal (chartRing ℂ ψ s)) (hP : P ≠ ⊤) :
    ∃ i, (⟨ψ (t i) / ψ s, n_gen ψ s (t i)⟩ : chartRing ℂ ψ s) ∉ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨V, hV, hPV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (chartRing ℂ ψ s).toSubring) P hP
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => V.valuation (φ i)
  have hc : ∀ c : ℂ, algebraMap ℂ K c ∈ V := fun c =>
    hV ((chartRing ℂ ψ s).algebraMap_mem c)
  let W : Subalgebra ℂ K := { V.toSubring with algebraMap_mem' := hc }
  have h1 : chartRing ℂ φ i ≤ W := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    change φ j / φ i ∈ V
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi j) zero_le
  have h2 : ψ s / ψ (t i) ∈ V := by
    have h3 : ψ s / ψ (t i) ∈ n_B (chartRing ℂ φ i) := h i ▸ n_gen ψ (t i) s
    have h4 : IsIntegral V (ψ s / ψ (t i)) := n_top h1 h3
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h4
    rw [← hy]
    exact y.2
  have h5 : ψ (t i) / ψ s ∈ V.nonunits := hPV ⟨_, hcon i, rfl⟩
  rw [V.mem_nonunits_iff] at h5
  rw [← V.valuation_le_one_iff] at h2
  have h6 : V.valuation (ψ s / ψ (t i)) * V.valuation (ψ (t i) / ψ s) = 1 := by
    rw [← map_mul, div_mul_div_cancel₀ (hψ _), div_self (hψ _), map_one]
  exact absurd h6 (mul_lt_one_of_nonneg_of_lt_one_right h2 zero_le h5).ne

theorem n_loc_eq {A : Subalgebra ℂ K} {w : K} [IsFractionRing A K]
    (hc : IsIntegrallyClosed (loc A w)) : loc A w = loc (n_B A) w := by
  have := loc_frac A w
  refine le_antisymm (Algebra.adjoin_mono (Set.insert_subset_insert (n_le A)))
    (Algebra.adjoin_le ?_)
  rintro x (rfl | hx)
  · exact inv_mem_loc A w
  · obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (n_top (le_loc A w) hx)
    rw [← hy]
    exact y.2

end NAlg

/-! The normalized model. -/

section NGeo
variable {K : Type} [Field K] [Algebra ℂ K]

theorem n_unique {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π]
    {η : Spec (CommRingCat.of K) ⟶ X} {A : Subalgebra ℂ K}
    {d d' : Spec (CommRingCat.of A) ⟶ X} (h : IsChart η A d) (h' : IsChart η A d') : d = d' := by
  have h1 : IsDominant (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
    isDominant_spec_of_injective _ Subtype.val_injective
  refine ext_of_isDominant_of_isSeparated π ?_ (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ?_
  · refine ext_of_isDominant (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ?_
    rw [← Category.assoc, h.2, ← Category.assoc, h'.2]
  · rw [h.2, h'.2]

theorem n_range {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π]
    {η : Spec (CommRingCat.of K) ⟶ X} {A A' : Subalgebra ℂ K}
    (hA : A = A') {d : Spec (CommRingCat.of A) ⟶ X} {d' : Spec (CommRingCat.of A') ⟶ X}
    (h : IsChart η A d) (h' : IsChart η A' d') : Set.range d = Set.range d' := by
  subst hA
  rw [n_unique π h h']

theorem n_move_le {M : ℕ} (ψ : Fin (M + 1) → K) (hψ : ∀ s, ψ s ≠ 0) (a b : Fin (M + 1)) :
    loc (chartRing ℂ ψ a) (ψ b / ψ a) ≤ loc (chartRing ℂ ψ b) (ψ a / ψ b) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · rw [inv_div]
    exact le_loc _ _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  · refine (Algebra.adjoin_le ?_ : chartRing ℂ ψ a ≤ _) hx
    rintro _ ⟨k, rfl⟩
    have h : ψ k / ψ a = ψ k / ψ b * (ψ a / ψ b)⁻¹ := by
      have := hψ a
      have := hψ b
      field_simp
    change ψ k / ψ a ∈ _
    rw [h]
    exact mul_mem (le_loc _ _ (Algebra.subset_adjoin ⟨k, rfl⟩)) (inv_mem_loc _ _)

theorem n_cover {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π]
    {η : Spec (CommRingCat.of K) ⟶ X}
    {M : ℕ} (ψ : Fin (M + 1) → K) (hψ : ∀ s, ψ s ≠ 0)
    (d : (i : Fin (M + 1)) → Spec (CommRingCat.of (chartRing ℂ ψ i)) ⟶ X)
    (hd : ∀ i, IsChart η (chartRing ℂ ψ i) (d i)) (a b : Fin (M + 1))
    (hba : ψ b / ψ a ∈ chartRing ℂ ψ a) (P : Spec (CommRingCat.of (chartRing ℂ ψ a)))
    (hP : (⟨ψ b / ψ a, hba⟩ : chartRing ℂ ψ a) ∉ P.asIdeal) : d a P ∈ Set.range (d b) := by
  have hab : ψ a / ψ b ∈ chartRing ℂ ψ b := Algebra.subset_adjoin ⟨a, rfl⟩
  obtain ⟨c1, r1⟩ := loc_chart (hd a) hba (div_ne_zero (hψ b) (hψ a))
  obtain ⟨c2, r2⟩ := loc_chart (hd b) hab (div_ne_zero (hψ a) (hψ b))
  have h := n_range π (le_antisymm (n_move_le ψ hψ a b) (n_move_le ψ hψ b a)) c1 c2
  have h1 : d a P ∈ d a '' {P | (⟨ψ b / ψ a, hba⟩ : chartRing ℂ ψ a) ∉ P.asIdeal} := ⟨P, hP, rfl⟩
  rw [← r1, h, r2] at h1
  obtain ⟨Q, -, hQ⟩ := h1
  exact ⟨Q, hQ⟩

theorem n_stalk (R : CommRingCat.{0}) [IsDomain R] [IsIntegrallyClosed R] (x : Spec R) :
    IsDomain ((Spec R).presheaf.stalk x) ∧ IsIntegrallyClosed ((Spec R).presheaf.stalk x) := by
  let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have hx : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  have h2 : x.asIdeal.primeCompl ≤ nonZeroDivisors R := x.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ h2,
    isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl h2⟩

end NGeo

/-- T2: normal projective model. -/
theorem compactify {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (φ : Fin (m + 1) → K)
    (hφ : ∀ i, φ i ≠ 0) (hfr : ∀ i, IsFractionRing (chartRing ℂ φ i) K) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ)) (η : Spec (CommRingCat.of K) ⟶ X),
      normalIntegralVariety X ∧ IsProper π ∧ projectiveOver π ∧ IsDominant η ∧
      η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ∧
      ∀ (i : Fin (m + 1)) (w : K), w ∈ chartRing ℂ φ i → w ≠ 0 →
        IsIntegrallyClosed (loc (chartRing ℂ φ i) w) →
        ∃ e : Spec (CommRingCat.of (loc (chartRing ℂ φ i) w)) ⟶ X,
          IsChart η (loc (chartRing ℂ φ i) w) e := by
  obtain ⟨M, ψ, t, hψ, ht⟩ := n_alg φ hφ hfr
  obtain ⟨X, π, η, d, hXi, hπ, hproj, hdom, hη, hd, hcov⟩ := model_projective ψ hψ
  have hcl : ∀ i, IsIntegrallyClosed (chartRing ℂ ψ (t i)) := fun i => by
    have := hfr i
    rw [ht]
    exact n_closed _
  refine ⟨X, π, η, ⟨hXi, fun x => ?_⟩, hπ, hproj, hdom, hη, fun i w hw hw0 hc => ?_⟩
  · obtain ⟨s, P, rfl⟩ := hcov x
    obtain ⟨i, hi⟩ := n_val φ ψ hψ t ht s P.asIdeal P.isPrime.ne_top
    obtain ⟨Q, hQ⟩ := n_cover π ψ hψ d hd s (t i) _ P hi
    rw [← hQ]
    have := (hd (t i)).1
    have : IsIntegrallyClosed (CommRingCat.of (chartRing ℂ ψ (t i))) := hcl i
    exact (stalk_iff (d (t i)) Q).2 (n_stalk (CommRingCat.of (chartRing ℂ ψ (t i))) Q)
  · have := hfr i
    have h2 := (loc_chart (hd (t i)) (g := w) (by rw [ht]; exact n_le _ hw) hw0).1
    have key : ∀ L : Subalgebra ℂ K, L = loc (chartRing ℂ ψ (t i)) w →
        ∃ e : Spec (CommRingCat.of L) ⟶ X, IsChart η L e := by
      rintro _ rfl
      exact ⟨_, h2⟩
    exact key _ (by rw [n_loc_eq hc, ht])

/-! The tower. -/

theorem n_inj {X Y : Scheme.{0}} (f : X ⟶ Y) (O : Y.Opens) [IsIso (f ∣_ O)] {x y : X}
    (hx : f x ∈ O) (h : f x = f y) : x = y := by
  have hy : f y ∈ O := h ▸ hx
  have key : ∀ (z : X) (hz : f z ∈ O), O.ι ((f ∣_ O) ⟨z, hz⟩) = f z := fun z hz =>
    congrArg (fun g : (f ⁻¹ᵁ O).toScheme ⟶ Y => g ⟨z, hz⟩) (morphismRestrict_ι f O)
  have h1 : (f ∣_ O) ⟨x, hx⟩ = (f ∣_ O) ⟨y, hy⟩ := by
    apply O.ι.isOpenEmbedding.injective
    rw [key, key, h]
  exact congrArg Subtype.val ((f ∣_ O).isOpenEmbedding.injective h1)

theorem n_restrict {X Y : Scheme.{0}} (f : X ⟶ Y) {O O' : Y.Opens} (h : O' ≤ O) [IsIso (f ∣_ O)] :
    IsIso (f ∣_ O') :=
  isIso_of_factor f O (isPullback_morphismRestrict f O').flip (by
    rw [Scheme.Opens.range_ι]; exact h)

theorem n_excLocus_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] : exceptionalLocus f = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x h
  exact h ⟨⊤, trivial, (isPullback_morphismRestrict f ⊤).isIso_fst_of_isIso⟩

theorem n_step {X Y : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    (υ : Y ⟶ Spec (CommRingCat.of ℂ)) (p : X ⟶ Y) (hY : normalIntegralVariety Y)
    (hυ : IsProper υ) (hp : p ≫ υ = π) (O : Y.Opens) (hO : IsIso (p ∣_ O)) {C S : Set X}
    (hC : p ⁻¹' (O : Set Y) = Cᶜ) (hCS : Disjoint C S) (d : Nonempty (Datum π S)) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of ℂ)) (f : Y ⟶ Z),
      normalIntegralVariety Z ∧ IsProper ζ ∧ f ≫ ζ = υ ∧ IsProper f ∧ birationalMorphism f ∧
      contractsFinitelyManyRationalCurves υ f ∧ p ⁻¹' exceptionalLocus f = S ∧
      ∃ O' : Z.Opens, (p ≫ f) ⁻¹' (O' : Set Z) = (C ∪ S)ᶜ ∧ IsIso ((p ≫ f) ∣_ O') := by
  obtain ⟨d⟩ := d
  have hS : S ⊆ (p ⁻¹ᵁ O : X.Opens) := by
    intro x hx
    change x ∈ p ⁻¹' (O : Set Y)
    rw [hC]
    exact fun h => Set.disjoint_left.1 hCS h hx
  have hφ : ((p ∣_ O) ≫ O.ι) ≫ υ = (p ⁻¹ᵁ O).ι ≫ π := by
    rw [morphismRestrict_ι, Category.assoc, hp]
  obtain ⟨d'⟩ := transport π υ (p ⁻¹ᵁ O) ((p ∣_ O) ≫ O.ι) hφ hS d
  have hT : p ⁻¹' (((p ∣_ O) ≫ O.ι) '' ((p ⁻¹ᵁ O).ι ⁻¹' S)) = S := by
    ext x
    constructor
    · rintro ⟨u, hu, hux⟩
      have h2 : p ((p ⁻¹ᵁ O).ι u) = p x := by
        rw [← hux, morphismRestrict_ι]
        rfl
      have h3 : (p ⁻¹ᵁ O).ι u = x := n_inj p O u.2 h2
      rw [← h3]
      exact hu
    · intro hx
      refine ⟨⟨x, hS hx⟩, hx, ?_⟩
      rw [morphismRestrict_ι]
      rfl
  generalize ((p ∣_ O) ≫ O.ι) '' ((p ⁻¹ᵁ O).ι ⁻¹' S) = T at d' hT
  obtain ⟨Z, ζ, f, hZ, hζ, hf, hfp, hfb, hfc, hfe, Q, hQ, hQi⟩ := glue υ hY d'
  refine ⟨Z, ζ, f, hZ, hζ, hf, hfp, hfb, hfc, by rw [hfe, hT], ?_⟩
  let O' : Z.Opens := Q ⊓ ⟨(f '' (O : Set Y)ᶜ)ᶜ,
    (f.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  have hfO : f ⁻¹' (O' : Set Z) = (O : Set Y) ∩ Tᶜ := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by_contra fun h => h2 ⟨y, h, rfl⟩, ?_⟩
      rw [← hQ]
      exact h1
    · rintro ⟨h1, h2⟩
      have h3 : f y ∈ Q := by rw [← hQ] at h2; exact h2
      refine ⟨h3, ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact hz (n_inj f Q h3 hzy.symm ▸ h1)
  refine ⟨O', ?_, ?_⟩
  · have : (p ≫ f) ⁻¹' (O' : Set Z) = p ⁻¹' (f ⁻¹' (O' : Set Z)) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp]
      rfl
    rw [this, hfO, Set.preimage_inter, hC, Set.preimage_compl, hT, Set.compl_union]
  · have h1 : IsIso (f ∣_ O') := n_restrict f (O := Q) inf_le_left
    have h2 : IsIso (p ∣_ (f ⁻¹ᵁ O')) := n_restrict p (O := O) fun y hy => (hfO.le hy).1
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' h2 h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee650bb2b8a975082fa2a635f9f1f6d9f4d82fe6/reductions/mo-501788.R1.lean (via LTS Wiki)
/-- T1: tower from infinitely many disjoint contractible curves. -/
theorem tower {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) (hX : normalIntegralVariety X)
    [IsProper π] (hp : projectiveOver π) (S : ℕ → Set X)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (d : ∀ k, Nonempty (Datum π (S k))) :
    ¬ everyTowerStabilizes ℂ := by
  intro stabilization
  classical
  let covered (n : ℕ) : Set X := {x | ∃ i < n, x ∈ S i}
  have zeroCover : covered 0 = ∅ := by ext x; simp [covered]
  have nextCover (n : ℕ) : covered (n+1) = covered n ∪ S n := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i, h, hx⟩
      · exact Or.inr hx
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
      · exact ⟨n, Nat.lt_succ_self _, hx⟩
  have disjointNext (n : ℕ) : Disjoint (covered n) (S n) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨i, hi, hx⟩ hn
    exact Set.disjoint_left.mp (hS i n hi.ne) hx hn
  let State (n : ℕ) :=
    {t : Σ Y : Scheme.{0}, (Y ⟶ Spec (CommRingCat.of ℂ)) × (X ⟶ Y) //
      normalIntegralVariety t.1 ∧ IsProper t.2.1 ∧ t.2.2 ≫ t.2.1 = π ∧
      ∃ O : t.1.Opens, t.2.2 ⁻¹' (O : Set t.1) = (covered n)ᶜ ∧ IsIso (t.2.2 ∣_ O)}
  let initial : State 0 :=
    ⟨⟨X, π, 𝟙 X⟩, hX, inferInstance, Category.id_comp _, ⊤, by
      rw [zeroCover, Set.compl_empty]; rfl,
      (isPullback_morphismRestrict (𝟙 X) ⊤).isIso_fst_of_isIso⟩
  have extend (n : ℕ) (s : State n) :
      ∃ (t : State (n+1)) (a : s.val.1 ⟶ t.val.1),
        s.val.2.2 ≫ a = t.val.2.2 ∧ a ≫ t.val.2.1 = s.val.2.1 ∧
        IsProper a ∧ birationalMorphism a ∧ contractsFinitelyManyRationalCurves s.val.2.1 a ∧
        s.val.2.2 ⁻¹' exceptionalLocus a = S n := by
    rcases s with ⟨⟨Y, υ, p⟩, normalY, properY, pbase, O, hO, hOi⟩
    obtain ⟨Z, ζ, f, h1, h2, h3, h4, h5, h6, h7, O', h8, h9⟩ :=
      n_step π υ p normalY properY pbase O hOi hO (disjointNext n) (d n)
    exact ⟨⟨⟨Z, ζ, p ≫ f⟩, h1, h2, by rw [← pbase, ← h3]; exact Category.assoc _ _ _,
      O', by rw [nextCover]; exact h8, h9⟩, f, rfl, h3, h4, h5, h6, h7⟩
  choose advance step good using extend
  let chain : (n : ℕ) → State n := Nat.rec initial advance
  let Y (n : ℕ) := (chain n).val.1
  let υ (n : ℕ) : Y n ⟶ Spec (CommRingCat.of ℂ) := (chain n).val.2.1
  let arrows (n : ℕ) : Y n ⟶ Y (n+1) := step n (chain n)
  have composite (n : ℕ) : fromStart Y arrows n = (chain n).val.2.2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (fun h => h ≫ arrows n) ih).trans (good n (chain n)).1
  have loci (n : ℕ) :
      (fromStart Y arrows n) ⁻¹' exceptionalLocus (arrows n) = S n := by
    rw [composite]
    exact (good n (chain n)).2.2.2.2.2
  obtain ⟨N, late⟩ := stabilization Y υ arrows
    (fun i => ⟨(chain i).property.1, (chain i).property.2.1⟩) hp
    (fun i => ⟨(good i (chain i)).2.1, (good i (chain i)).2.2.1,
      (good i (chain i)).2.2.2.1, (good i (chain i)).2.2.2.2.1⟩)
    (fun i l h => by simpa only [loci] using hS i l h)
  have : IsIso (arrows N) := late N le_rfl
  have empty : S N = ∅ := by
    rw [← loci N, n_excLocus_iso (arrows N), Set.preimage_empty]
  obtain ⟨D⟩ := d N
  obtain ⟨z⟩ := D.two.to_nonempty
  have hz : (D.c ≫ D.i) z ∈ S N := (Set.ext_iff.1 D.hS _).2 (Set.mem_range_self z)
  exact (Set.ext_iff.1 empty _).1 hz


theorem t_glue2 {K : Type} [Field K] [Algebra ℂ K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π]
    (η : Spec (CommRingCat.of K) ⟶ X) (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (A : Subalgebra ℂ K) (g : Bool → K) (hg : ∀ i, g i ∈ A) (hg0 : ∀ i, g i ≠ 0)
    (hcov : ∀ P : Spec (CommRingCat.of A), ∃ i, (⟨g i, hg i⟩ : A) ∉ P.asIdeal)
    (d : ∀ i, Spec (CommRingCat.of (loc A (g i))) ⟶ X) (hd : ∀ i, IsChart η (loc A (g i)) (d i)) :
    ∃ e, IsChart η A e := by
  have hoX := fun i => (hd i).1
  let dY : ∀ i, Spec (CommRingCat.of (loc A (g i))) ⟶ Spec (CommRingCat.of A) := fun i =>
    Spec.map (CommRingCat.ofHom (locHom A (g i)))
  have hoY : ∀ i, IsOpenImmersion (dY i) := fun i => by
    let := (locHom A (g i)).toAlgebra
    have := loc_isLocalization (hg i) (hg0 i)
    exact IsOpenImmersion.of_isLocalization (S := loc A (g i)) (⟨g i, hg i⟩ : A)
  have hr : ∀ i, Set.range (dY i) = {P : Spec (CommRingCat.of A) | (⟨g i, hg i⟩ : A) ∉ P.asIdeal} := by
    intro i
    let := (locHom A (g i)).toAlgebra
    have := loc_isLocalization (hg i) (hg0 i)
    exact PrimeSpectrum.localization_away_comap_range (loc A (g i)) (⟨g i, hg i⟩ : A)
  let e : ∀ i, Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (loc A (g i))) := fun i =>
    Spec.map (CommRingCat.ofHom (loc A (g i)).val.toRingHom)
  have he : ∀ i, IsDominant (e i) := fun i =>
    isDominant_spec_of_injective _ Subtype.val_injective
  let ηY : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom A.val.toRingHom)
  have hY : ∀ i, e i ≫ dY i = ηY := fun i => by
    rw [← Spec.map_comp]; rfl
  let πY : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  have hπ : ∀ i, d i ≫ π = dY i ≫ πY := by
    intro i
    refine ext_of_isDominant (e i) ?_
    rw [← Category.assoc, (hd i).2, hη, ← Category.assoc, hY]
    change _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; rfl
  obtain ⟨φ, h1, h2, h3⟩ := birGlue (fun i => Spec (CommRingCat.of (loc A (g i)))) π πY η ηY
    e d dY (fun i => (hd i).2) hY hπ
  have : IsIso (⨆ i, (dY i).opensRange).ι := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨?_⟩⟩
    rw [← Set.range_eq_univ, Scheme.Opens.range_ι, Set.eq_univ_iff_forall]
    intro P
    obtain ⟨i, hi⟩ := hcov P
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    show P ∈ Set.range (dY i)
    rw [hr i]
    exact hi
  have := h1
  refine ⟨inv (⨆ i, (dY i).opensRange).ι ≫ φ, inferInstance, ?_⟩
  have h4 : ηY = e true ≫ chartLift _ dY true ≫ (⨆ i, (dY i).opensRange).ι := by
    rw [chartLift_ι, hY]
  change ηY ≫ _ = _
  rw [h4, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, h3, (hd true).2]

theorem t_cov {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) (x y g1 g2 : R)
    (h : x * g1 + y * g2 = 1) : g1 ∉ P ∨ g2 ∉ P := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr
    (h ▸ P.add_mem (P.mul_mem_left x hc.1) (P.mul_mem_left y hc.2)))


section t_generic
variable {K : Type} [Field K]

theorem t_g3 {q B : K} (hq : q ≠ 0) (hB : B ≠ 0) (x : K) :
    x / (-(q ^ 4 * B)) = -(x * q⁻¹ ^ 4) * B⁻¹ := by
  field_simp
theorem t_g41 {q : K} (hq : q ≠ 0) : q * q⁻¹ ^ 4 = q⁻¹ ^ 3 := by
  field_simp
theorem t_g42 {q : K} (hq : q ≠ 0) : q ^ 2 * q⁻¹ ^ 4 = q⁻¹ ^ 2 := by
  field_simp
theorem t_g43 {q : K} (hq : q ≠ 0) : q ^ 3 * q⁻¹ ^ 4 = q⁻¹ := by
  field_simp
theorem t_g44 {q : K} (hq : q ≠ 0) : q ^ 4 * q⁻¹ ^ 4 = 1 := by
  field_simp
theorem t_g5 {q : K} (hq : q ≠ 0) (p a : K) :
    p * q⁻¹ ^ 4 = (-(q⁻¹ ^ 2 * -(p * q ^ 2 + a * q)) - q⁻¹ * a) * q⁻¹ ^ 4 := by
  field_simp
  ring
theorem t_g6 {q : K} (hq : q ≠ 0) (B : K) : -(q ^ 4 * B) * q⁻¹ ^ 4 = -B := by
  field_simp
theorem t_g7 {q : K} (hq : q ≠ 0) (c B : K) : c * -(q ^ 4 * B) * q⁻¹ ^ 4 = -(c * B) := by
  field_simp
theorem t_g9 {q : K} (hq : q ≠ 0) (c B : K) : -(q ^ 4 * B) * c * q⁻¹ ^ 4 = -(B * c) := by
  field_simp
theorem t_g8 {q : K} (hq : q ≠ 0) (p a : K) :
    p * q⁻¹ ^ 4 = q⁻¹ ^ 2 + -((q ^ 2 - p) * q ^ 2 - (1 - a) * q) * q⁻¹ ^ 6 - (1 - a) * q⁻¹ ^ 5 := by
  field_simp
  ring
theorem t_g10 {q V : K} (hq : q ≠ 0) (hV : V ≠ 0) : q⁻¹ = q ^ 3 / V * (q ^ 4 / V)⁻¹ := by
  field_simp
theorem t_g12 {q B : K} (hq : q ≠ 0) (hB : B ≠ 0) : B⁻¹ = -(q ^ 4 / -(q ^ 4 * B)) := by
  field_simp
theorem t_g13 {q B : K} (hq : q ≠ 0) (hB : B ≠ 0) : (q ^ 4 / -(q ^ 4 * B))⁻¹ = -B := by
  field_simp
theorem t_g14 {q : K} (hq : q ≠ 0) (p a : K) :
    p = -(q⁻¹ ^ 2 * -(p * q ^ 2 + a * q)) - q⁻¹ * a := by
  field_simp
  ring
theorem t_g15 (q : K) : (-q⁻¹)⁻¹ = -q := by
  rw [inv_neg, inv_inv]
theorem t_g17 {q : K} (hq : q ≠ 0) (p a : K) :
    p = (-q⁻¹)⁻¹ ^ 2 + -((q ^ 2 - p) * q ^ 2 - (1 - a) * q) * (-q⁻¹) ^ 2 + (1 - a) * -q⁻¹ := by
  field_simp
  ring
theorem t_g1 {q : K} (hq : q ≠ 0) (p a : K) : -((q ^ 2 - p) * q ^ 2 - (1 - a) * q) =
    -(q ^ 4 * (1 + (2 * a - 1) * q⁻¹ ^ 3 + q⁻¹ ^ 4 * -(p * q ^ 2 + a * q))) := by
  field_simp
  ring
theorem t_g2 {q : K} (hq : q ≠ 0) (p a : K) : -(p * q ^ 2 + a * q) =
    -(q ^ 4 * (1 + (1 - 2 * a) * (-q⁻¹) ^ 3 + (-q⁻¹) ^ 4 * -((q ^ 2 - p) * q ^ 2 - (1 - a) * q))) := by
  field_simp
  ring
theorem t_g18 {c : K} (hc : c ≠ 0) (x : K) : x = x / c / (1 / c) := by
  field_simp
theorem t_gc1 (a f u : K) :
    -((2 * a - 1) * u ^ 2 + u ^ 3 * f) * u + 1 * (1 + (2 * a - 1) * u ^ 3 + u ^ 4 * f) = 1 := by
  ring
theorem t_gc2 (a v u : K) :
    -((1 - 2 * a) * u ^ 2 + u ^ 3 * v) * u + 1 * (1 + (1 - 2 * a) * u ^ 3 + u ^ 4 * v) = 1 := by
  ring

end t_generic

section t_sub
variable {K : Type} [Field K] [Algebra ℂ K]

theorem t_loc_le {A B : Subalgebra ℂ K} {g : K} (hA : A ≤ B) (hg : g⁻¹ ∈ B) : loc A g ≤ B :=
  Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨hg, fun _ hx => hA hx⟩)

theorem t_adj3_le {x y z : K} {B : Subalgebra ℂ K} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    Algebra.adjoin ℂ {x, y, z} ≤ B :=
  Algebra.adjoin_le (by rintro _ (rfl | rfl | rfl) <;> assumption)

theorem t_loc_one (A : Subalgebra ℂ K) : loc A 1 = A :=
  le_antisymm (t_loc_le le_rfl (by rw [inv_one]; exact one_mem _)) (le_loc A 1)

theorem t_mem_chart {m : ℕ} (ψ : Fin (m + 1) → K) (i j : Fin (m + 1)) :
    ψ j / ψ i ∈ chartRing ℂ ψ i :=
  Algebra.subset_adjoin ⟨j, rfl⟩

end t_sub

/-- The twelve coordinates of the projective model. -/
noncomputable def t_φ : Fin 12 → KK :=
  ![1, qK, qK ^ 2, qK ^ 3, qK ^ 4, pK, aK, fK, vM, aK * fK, aK * vM, fK * vM]

/-- The function whose inverse is the extra coordinate on the chart `f1 ≠ 0`. -/
noncomputable def t_b : KK := 1 + (2 * aK - 1) * qK⁻¹ ^ 3 + qK⁻¹ ^ 4 * fK

theorem t_vM_ne : vM ≠ 0 := by
  intro h
  apply fK_ne
  have h2 := congrArg PK h
  rwa [vM, PK_PK, map_zero] at h2

theorem t_vM_b : vM = -(qK ^ 4 * t_b) := by
  rw [vM_eq]
  exact t_g1 qK_ne pK aK

theorem t_fK_D : fK = -(qK ^ 4 * DK) := by
  rw [DK, uM_eq, vM_eq]
  exact t_g2 qK_ne pK aK

theorem t_b_ne : t_b ≠ 0 := fun h => t_vM_ne (by rw [t_vM_b, h, mul_zero, neg_zero])

theorem t_b_mem : t_b ∈ Ap := by
  have hu : qK⁻¹ ∈ Ap := (mem3 _ _ _).1
  have hf : fK ∈ Ap := (mem3 _ _ _).2.1
  have ha : aK ∈ Ap := (mem3 _ _ _).2.2
  show 1 + (2 * aK - 1) * qK⁻¹ ^ 3 + qK⁻¹ ^ 4 * fK ∈ Ap
  rw [two_mul]
  exact add_mem (add_mem (one_mem _) (mul_mem (sub_mem (add_mem ha ha) (one_mem _))
    (pow_mem hu 3))) (mul_mem (pow_mem hu 4) hf)

theorem t_phi_ne : ∀ i, t_φ i ≠ 0 := by
  intro i
  fin_cases i
  all_goals first | exact one_ne_zero | exact qK_ne | exact pow_ne_zero _ qK_ne | exact pK_ne | exact aK_ne | exact fK_ne | exact t_vM_ne | exact mul_ne_zero aK_ne fK_ne | exact mul_ne_zero aK_ne t_vM_ne | exact mul_ne_zero fK_ne t_vM_ne

theorem t_phi_frac (i : Fin 12) : IsFractionRing (chartRing ℂ t_φ i) KK := by
  have h : ∀ k, t_φ k / t_φ i ∈
      IntermediateField.adjoin ℂ ((chartRing ℂ t_φ i : Subalgebra ℂ KK) : Set KK) :=
    fun k => IntermediateField.subset_adjoin ℂ _ (t_mem_chart t_φ i k)
  have hm : ∀ j, t_φ j ∈
      IntermediateField.adjoin ℂ ((chartRing ℂ t_φ i : Subalgebra ℂ KK) : Set KK) := by
    intro j
    rw [t_g18 (t_phi_ne i) (t_φ j)]
    exact div_mem (h j) (h 0)
  exact frac_of _ (hm 1) (hm 5) (hm 6)

theorem t_chart0 : chartRing ℂ t_φ 0 = A0 := by
  have hq : qK ∈ A0 := (mem3 _ _ _).1
  have hp : pK ∈ A0 := (mem3 _ _ _).2.1
  have ha : aK ∈ A0 := (mem3 _ _ _).2.2
  have hf : fK ∈ A0 := neg_mem (add_mem (mul_mem hp (pow_mem hq 2)) (mul_mem ha hq))
  have hv : vM ∈ A0 := by
    rw [vM_eq]
    exact neg_mem (sub_mem (mul_mem (sub_mem (pow_mem hq 2) hp) (pow_mem hq 2))
      (mul_mem (sub_mem (one_mem _) ha) hq))
  have hc : ∀ j, t_φ j ∈ chartRing ℂ t_φ 0 := fun j => by
    have h := t_mem_chart t_φ 0 j
    rwa [show t_φ j / t_φ 0 = t_φ j from div_one (t_φ j)] at h
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    show t_φ j / 1 ∈ A0
    rw [div_one]
    fin_cases j
    exacts [one_mem _, hq, pow_mem hq 2, pow_mem hq 3, pow_mem hq 4, hp, ha, hf, hv,
      mul_mem ha hf, mul_mem ha hv, mul_mem hf hv]
  · exact t_adj3_le (hc 1) (hc 5) (hc 6)

theorem t_memAp (j : Fin 12) : t_φ j * qK⁻¹ ^ 4 ∈ Ap := by
  have hu : qK⁻¹ ∈ Ap := (mem3 _ _ _).1
  have hf : fK ∈ Ap := (mem3 _ _ _).2.1
  have ha : aK ∈ Ap := (mem3 _ _ _).2.2
  have hb := t_b_mem
  fin_cases j
  · show 1 * qK⁻¹ ^ 4 ∈ Ap
    rw [one_mul]; exact pow_mem hu 4
  · show qK * qK⁻¹ ^ 4 ∈ Ap
    rw [t_g41 qK_ne]; exact pow_mem hu 3
  · show qK ^ 2 * qK⁻¹ ^ 4 ∈ Ap
    rw [t_g42 qK_ne]; exact pow_mem hu 2
  · show qK ^ 3 * qK⁻¹ ^ 4 ∈ Ap
    rw [t_g43 qK_ne]; exact hu
  · show qK ^ 4 * qK⁻¹ ^ 4 ∈ Ap
    rw [t_g44 qK_ne]; exact one_mem _
  · show pK * qK⁻¹ ^ 4 ∈ Ap
    rw [t_g5 qK_ne pK aK]
    exact mul_mem (sub_mem (neg_mem (mul_mem (pow_mem hu 2) hf)) (mul_mem hu ha)) (pow_mem hu 4)
  · exact mul_mem ha (pow_mem hu 4)
  · exact mul_mem hf (pow_mem hu 4)
  · show vM * qK⁻¹ ^ 4 ∈ Ap
    rw [t_vM_b, t_g6 qK_ne]; exact neg_mem hb
  · exact mul_mem (mul_mem ha hf) (pow_mem hu 4)
  · show aK * vM * qK⁻¹ ^ 4 ∈ Ap
    rw [t_vM_b, t_g7 qK_ne]; exact neg_mem (mul_mem ha hb)
  · show fK * vM * qK⁻¹ ^ 4 ∈ Ap
    rw [t_vM_b, t_g7 qK_ne]; exact neg_mem (mul_mem hf hb)

theorem t_memAm (j : Fin 12) : t_φ j * qK⁻¹ ^ 4 ∈ Am := by
  have hum : uM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).1
  have hvm : vM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.1
  have h1a : 1 - aK ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.2
  have ha : aK ∈ Am := by
    have h := sub_mem (one_mem Am) h1a
    rwa [sub_sub_cancel] at h
  have hu : qK⁻¹ ∈ Am := by
    have h := neg_mem hum
    rwa [uM_eq, neg_neg] at h
  have hv : -((qK ^ 2 - pK) * qK ^ 2 - (1 - aK) * qK) ∈ Am := by rw [← vM_eq]; exact hvm
  have hD := EK_mem_Am.2
  fin_cases j
  · show 1 * qK⁻¹ ^ 4 ∈ Am
    rw [one_mul]; exact pow_mem hu 4
  · show qK * qK⁻¹ ^ 4 ∈ Am
    rw [t_g41 qK_ne]; exact pow_mem hu 3
  · show qK ^ 2 * qK⁻¹ ^ 4 ∈ Am
    rw [t_g42 qK_ne]; exact pow_mem hu 2
  · show qK ^ 3 * qK⁻¹ ^ 4 ∈ Am
    rw [t_g43 qK_ne]; exact hu
  · show qK ^ 4 * qK⁻¹ ^ 4 ∈ Am
    rw [t_g44 qK_ne]; exact one_mem _
  · show pK * qK⁻¹ ^ 4 ∈ Am
    rw [t_g8 qK_ne pK aK]
    exact sub_mem (add_mem (pow_mem hu 2) (mul_mem hv (pow_mem hu 6))) (mul_mem h1a (pow_mem hu 5))
  · exact mul_mem ha (pow_mem hu 4)
  · show fK * qK⁻¹ ^ 4 ∈ Am
    rw [t_fK_D, t_g6 qK_ne]; exact neg_mem hD
  · exact mul_mem hvm (pow_mem hu 4)
  · show aK * fK * qK⁻¹ ^ 4 ∈ Am
    rw [t_fK_D, t_g7 qK_ne]; exact neg_mem (mul_mem ha hD)
  · exact mul_mem (mul_mem ha hvm) (pow_mem hu 4)
  · show fK * vM * qK⁻¹ ^ 4 ∈ Am
    rw [t_fK_D, t_g9 qK_ne]; exact neg_mem (mul_mem hD hvm)

theorem t_chart8 : loc (chartRing ℂ t_φ 8) (qK ^ 4 / vM) = loc Ap t_b := by
  have hc := t_mem_chart t_φ 8
  apply le_antisymm
  · refine t_loc_le (Algebra.adjoin_le ?_) ?_
    · rintro _ ⟨j, rfl⟩
      show t_φ j / vM ∈ loc Ap t_b
      rw [t_vM_b, t_g3 qK_ne t_b_ne]
      exact mul_mem (neg_mem (le_loc _ _ (t_memAp j))) (inv_mem_loc _ _)
    · rw [show (qK ^ 4 / vM)⁻¹ = -t_b by rw [t_vM_b]; exact t_g13 qK_ne t_b_ne]
      exact le_loc _ _ (neg_mem t_b_mem)
  · refine t_loc_le (t_adj3_le ?_ ?_ ?_) ?_
    · rw [t_g10 qK_ne t_vM_ne]
      exact mul_mem (le_loc _ _ (hc 3)) (inv_mem_loc _ _)
    · have h := le_loc _ (qK ^ 4 / vM) (hc 11)
      rwa [show t_φ 11 / t_φ 8 = fK from mul_div_cancel_right₀ fK t_vM_ne] at h
    · have h := le_loc _ (qK ^ 4 / vM) (hc 10)
      rwa [show t_φ 10 / t_φ 8 = aK from mul_div_cancel_right₀ aK t_vM_ne] at h
    · rw [show t_b⁻¹ = -(t_φ 4 / t_φ 8) by
        show _ = -(qK ^ 4 / vM)
        rw [t_vM_b]; exact t_g12 qK_ne t_b_ne]
      exact neg_mem (le_loc _ _ (hc 4))

theorem t_chart7 : loc (chartRing ℂ t_φ 7) (qK ^ 4 / fK) = loc Am DK := by
  have hc := t_mem_chart t_φ 7
  have hD := EK_mem_Am.2
  apply le_antisymm
  · refine t_loc_le (Algebra.adjoin_le ?_) ?_
    · rintro _ ⟨j, rfl⟩
      show t_φ j / fK ∈ loc Am DK
      rw [t_fK_D, t_g3 qK_ne DK_ne]
      exact mul_mem (neg_mem (le_loc _ _ (t_memAm j))) (inv_mem_loc _ _)
    · rw [show (qK ^ 4 / fK)⁻¹ = -DK by rw [t_fK_D]; exact t_g13 qK_ne DK_ne]
      exact le_loc _ _ (neg_mem hD)
  · refine t_loc_le ?_ ?_
    · rw [Am_eq]
      refine t_adj3_le ?_ ?_ ?_
      · rw [show uM = -(t_φ 3 / t_φ 7 * (t_φ 4 / t_φ 7)⁻¹) by
          rw [uM_eq]; exact congrArg Neg.neg (t_g10 qK_ne fK_ne)]
        exact neg_mem (mul_mem (le_loc _ _ (hc 3)) (inv_mem_loc _ _))
      · have h := le_loc _ (qK ^ 4 / fK) (hc 11)
        rwa [show t_φ 11 / t_φ 7 = vM from mul_div_cancel_left₀ vM fK_ne] at h
      · have h := le_loc _ (qK ^ 4 / fK) (hc 9)
        rw [show t_φ 9 / t_φ 7 = aK from mul_div_cancel_right₀ aK fK_ne] at h
        exact sub_mem (one_mem _) h
    · rw [show DK⁻¹ = -(t_φ 4 / t_φ 7) by
        show _ = -(qK ^ 4 / fK)
        rw [t_fK_D]; exact t_g12 qK_ne DK_ne]
      exact neg_mem (le_loc _ _ (hc 4))

theorem t_locAp : loc Ap qK⁻¹ = loc A0 qK := by
  have hq : qK ∈ A0 := (mem3 _ _ _).1
  have hp : pK ∈ A0 := (mem3 _ _ _).2.1
  have ha : aK ∈ A0 := (mem3 _ _ _).2.2
  have hu : qK⁻¹ ∈ Ap := (mem3 _ _ _).1
  have hf : fK ∈ Ap := (mem3 _ _ _).2.1
  have ha' : aK ∈ Ap := (mem3 _ _ _).2.2
  apply le_antisymm
  · refine t_loc_le (t_adj3_le (inv_mem_loc _ _) (le_loc _ _ ?_) (le_loc _ _ ha)) ?_
    · exact neg_mem (add_mem (mul_mem hp (pow_mem hq 2)) (mul_mem ha hq))
    · rw [inv_inv]; exact le_loc _ _ hq
  · refine t_loc_le (t_adj3_le ?_ ?_ (le_loc _ _ ha')) (le_loc _ _ hu)
    · have h := inv_mem_loc Ap qK⁻¹
      rwa [inv_inv] at h
    · rw [show pK = -(qK⁻¹ ^ 2 * fK) - qK⁻¹ * aK from t_g14 qK_ne pK aK]
      exact le_loc _ _ (sub_mem (neg_mem (mul_mem (pow_mem hu 2) hf)) (mul_mem hu ha'))

theorem t_locAm : loc Am uM = loc A0 qK := by
  have hq : qK ∈ A0 := (mem3 _ _ _).1
  have hp : pK ∈ A0 := (mem3 _ _ _).2.1
  have ha : aK ∈ A0 := (mem3 _ _ _).2.2
  have hum : uM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).1
  have hvm : vM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.1
  have h1a : 1 - aK ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.2
  apply le_antisymm
  · refine t_loc_le ?_ ?_
    · rw [Am_eq]
      refine t_adj3_le ?_ ?_ (le_loc _ _ (sub_mem (one_mem _) ha))
      · rw [uM_eq]; exact neg_mem (inv_mem_loc _ _)
      · rw [vM_eq]
        exact le_loc _ _ (neg_mem (sub_mem (mul_mem (sub_mem (pow_mem hq 2) hp) (pow_mem hq 2))
          (mul_mem (sub_mem (one_mem _) ha) hq)))
    · rw [show uM⁻¹ = -qK by rw [uM_eq]; exact t_g15 qK]
      exact le_loc _ _ (neg_mem hq)
  · refine t_loc_le (t_adj3_le ?_ ?_ ?_) ?_
    · rw [show qK = -uM⁻¹ by rw [uM_eq, t_g15, neg_neg]]
      exact neg_mem (inv_mem_loc _ _)
    · rw [show pK = uM⁻¹ ^ 2 + vM * uM ^ 2 + (1 - aK) * uM by
        rw [uM_eq, vM_eq]; exact t_g17 qK_ne pK aK]
      exact add_mem (add_mem (pow_mem (inv_mem_loc _ _) 2)
        (mul_mem (le_loc _ _ hvm) (pow_mem (le_loc _ _ hum) 2)))
        (mul_mem (le_loc _ _ h1a) (le_loc _ _ hum))
    · have h := le_loc _ uM (sub_mem (one_mem Am) h1a)
      rwa [sub_sub_cancel] at h
    · rw [show qK⁻¹ = -uM by rw [uM_eq, neg_neg]]
      exact neg_mem (le_loc _ _ hum)

theorem t_glue2' {K : Type} [Field K] [Algebra ℂ K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π]
    (η : Spec (CommRingCat.of K) ⟶ X) (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (A : Subalgebra ℂ K) {g₁ g₂ : K} (hg₁ : g₁ ∈ A) (hg₂ : g₂ ∈ A) (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0)
    (x y : A) (hxy : x * ⟨g₁, hg₁⟩ + y * ⟨g₂, hg₂⟩ = 1)
    (c₁ : ∃ d, IsChart η (loc A g₁) d) (c₂ : ∃ d, IsChart η (loc A g₂) d) :
    ∃ d, IsChart η A d := by
  obtain ⟨d₁, e₁⟩ := c₁
  obtain ⟨d₂, e₂⟩ := c₂
  exact t_glue2 π η hη A (fun i => cond i g₁ g₂)
    (fun i => match i with | true => hg₁ | false => hg₂)
    (fun i => match i with | true => h₁ | false => h₂)
    (fun P => (t_cov P.asIdeal P.isPrime x y _ _ hxy).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩))
    (fun i => match i with | true => d₁ | false => d₂)
    (fun i => match i with | true => e₁ | false => e₂)

theorem threefold : ∃ (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ))
    (η : Spec (CommRingCat.of KK) ⟶ X), normalIntegralVariety X ∧ IsProper π ∧ projectiveOver π ∧
      η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)) ∧
      (∃ d, IsChart η A0 d) ∧ (∃ d, IsChart η Ap d) ∧ (∃ d, IsChart η Am d) := by
  obtain ⟨X, π, η, hX, hp, hproj, -, hη, hch⟩ := compactify t_φ t_phi_ne t_phi_frac
  refine ⟨X, π, η, hX, hp, hproj, hη, ?_⟩
  have := hp
  have := Ap_closed
  have := Am_closed
  have hq0 : qK ∈ A0 := (mem3 _ _ _).1
  have c0 : ∃ d, IsChart η A0 d := by
    have h := hch 0 1 (one_mem _) one_ne_zero (by rw [t_loc_one, t_chart0]; exact A0_closed)
    rwa [t_loc_one, t_chart0] at h
  have cq : ∃ d, IsChart η (loc A0 qK) d := by
    obtain ⟨d, hd⟩ := c0
    exact ⟨_, (loc_chart hd hq0 qK_ne).1⟩
  have cAp : ∃ d, IsChart η Ap d := by
    have hu : qK⁻¹ ∈ Ap := (mem3 _ _ _).1
    have hf : fK ∈ Ap := (mem3 _ _ _).2.1
    have ha : aK ∈ Ap := (mem3 _ _ _).2.2
    have h2 : 2 * aK - 1 ∈ Ap := by
      rw [two_mul]; exact sub_mem (add_mem ha ha) (one_mem _)
    refine t_glue2' π η hη Ap hu t_b_mem (inv_ne_zero qK_ne) t_b_ne
      ⟨_, neg_mem (add_mem (mul_mem h2 (pow_mem hu 2)) (mul_mem (pow_mem hu 3) hf))⟩ 1
      (Subtype.ext (t_gc1 aK fK qK⁻¹)) ?_ ?_
    · rw [t_locAp]; exact cq
    · have h := hch 8 (qK ^ 4 / vM) (t_mem_chart t_φ 8 4)
        (div_ne_zero (pow_ne_zero 4 qK_ne) t_vM_ne) (by rw [t_chart8]; exact loc_closed t_b_mem t_b_ne)
      rwa [t_chart8] at h
  have cAm : ∃ d, IsChart η Am d := by
    have hum : uM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).1
    have hvm : vM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.1
    have h1a : 1 - aK ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.2
    have hD := EK_mem_Am.2
    have h2 : 1 - 2 * aK ∈ Am := by
      rw [show (1 : KK) - 2 * aK = (1 - aK) + (1 - aK) - 1 by ring]
      exact sub_mem (add_mem h1a h1a) (one_mem _)
    have hu0 : uM ≠ 0 := by
      rw [uM_eq]; exact neg_ne_zero.mpr (inv_ne_zero qK_ne)
    refine t_glue2' π η hη Am hum hD hu0 DK_ne
      ⟨_, neg_mem (add_mem (mul_mem h2 (pow_mem hum 2)) (mul_mem (pow_mem hum 3) hvm))⟩ 1
      (Subtype.ext (t_gc2 aK vM uM)) ?_ ?_
    · rw [t_locAm]; exact cq
    · have h := hch 7 (qK ^ 4 / fK) (t_mem_chart t_φ 7 4)
        (div_ne_zero (pow_ne_zero 4 qK_ne) fK_ne) (by rw [t_chart7]; exact loc_closed hD DK_ne)
      rwa [t_chart7] at h
  exact ⟨c0, cAp, cAm⟩

theorem t_lev_pt (θ : KK ≃ₐ[ℂ] KK) {A B : Subalgebra ℂ KK} (hAB : B = A.map θ.toAlgHom) {c c' : ℂ}
    (hc' : aK - algebraMap ℂ KK c' ∈ A)
    (hθ : θ (aK - algebraMap ℂ KK c') = -(aK - algebraMap ℂ KK c))
    (P : Spec (CommRingCat.of B))
    (hP : ∃ h : aK - algebraMap ℂ KK c ∈ B, (⟨_, h⟩ : B) ∈ P.asIdeal) :
    ∃ P' : Spec (CommRingCat.of A), (∀ a : A, a ∈ P'.asIdeal ↔
      (⟨θ a, by rw [hAB]; exact ⟨a, a.2, rfl⟩⟩ : B) ∈ P.asIdeal) ∧
      ∃ h : aK - algebraMap ℂ KK c' ∈ A, (⟨_, h⟩ : A) ∈ P'.asIdeal := by
  have hmem : ∀ a : A, θ a ∈ B := fun a => by rw [hAB]; exact ⟨a, a.2, rfl⟩
  let t : A →+* B :=
    { toFun := fun a => ⟨θ a, hmem a⟩
      map_one' := Subtype.ext (map_one θ)
      map_mul' := fun a b => Subtype.ext (map_mul θ (a : KK) b)
      map_zero' := Subtype.ext (map_zero θ)
      map_add' := fun a b => Subtype.ext (map_add θ (a : KK) b) }
  have := P.isPrime
  obtain ⟨h, hP⟩ := hP
  refine ⟨(PrimeSpectrum.mk (P.asIdeal.comap t) inferInstance : PrimeSpectrum A),
    fun a => Iff.rfl, hc', ?_⟩
  show (⟨θ (aK - algebraMap ℂ KK c'), hmem ⟨_, hc'⟩⟩ : B) ∈ P.asIdeal
  have e : (⟨θ (aK - algebraMap ℂ KK c'), hmem ⟨_, hc'⟩⟩ : B) = -⟨_, h⟩ := Subtype.ext hθ
  rw [e]
  exact neg_mem hP

/-- The points of a chart where `a` takes the value `c`. -/
def t_levIn {X : Scheme.{0}} {A : Subalgebra ℂ KK} (d : Spec (CommRingCat.of A) ⟶ X) (c : ℂ) :
    Set X :=
  d '' {P | ∃ h : aK - algebraMap ℂ KK c ∈ A, (⟨_, h⟩ : A) ∈ P.asIdeal}

/-- The level set `a = c` in the union of the three charts. -/
def t_lev {X : Scheme.{0}} (d0 : Spec (CommRingCat.of A0) ⟶ X) (dp : Spec (CommRingCat.of Ap) ⟶ X)
    (dm : Spec (CommRingCat.of Am) ⟶ X) (c : ℂ) : Set X :=
  t_levIn d0 c ∪ t_levIn dp c ∪ t_levIn dm c

section t_curves
variable {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral X] [IsSeparated π] (η : Spec (CommRingCat.of KK) ⟶ X)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)))
    (d0 : Spec (CommRingCat.of A0) ⟶ X) (dp : Spec (CommRingCat.of Ap) ⟶ X)
    (dm : Spec (CommRingCat.of Am) ⟶ X)
    (h0 : IsChart η A0 d0) (hp : IsChart η Ap dp) (hm : IsChart η Am dm)
include hη h0 hp hm

omit hm in
theorem t_base : ∃ T ⊆ t_lev d0 dp dm 0, Nonempty (Datum π T) := by
  obtain ⟨S, hd, hS⟩ := baseDatum π η hη d0 dp h0 hp
  have e : aK - algebraMap ℂ KK 0 = aK := by rw [map_zero, sub_zero]
  refine ⟨S, fun x hx => ?_, hd⟩
  rcases hS x hx with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩
  · have h : aK - algebraMap ℂ KK 0 ∈ A0 := by rw [e]; exact aK_mem_A0
    have hh : (⟨aK - algebraMap ℂ KK 0, h⟩ : A0) = ⟨aK, aK_mem_A0⟩ := Subtype.ext e
    exact Or.inl (Or.inl ⟨P, ⟨h, hh ▸ hP⟩, rfl⟩)
  · have h : aK - algebraMap ℂ KK 0 ∈ Ap := by rw [e]; exact aK_mem_Ap
    have hh : (⟨aK - algebraMap ℂ KK 0, h⟩ : Ap) = ⟨aK, aK_mem_Ap⟩ := Subtype.ext e
    exact Or.inl (Or.inr ⟨P, ⟨h, hh ▸ hP⟩, rfl⟩)

theorem t_stepP (c : ℂ) (T : Set X) (hT : T ⊆ t_lev d0 dp dm c) (hd : Nonempty (Datum π T)) :
    ∃ T' ⊆ t_lev d0 dp dm (1 - c), Nonempty (Datum π T') := by
  have ham : aK ∈ Am := by
    have h1a : 1 - aK ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.2
    have h := sub_mem (one_mem Am) h1a
    rwa [sub_sub_cancel] at h
  have hθ : PK (aK - algebraMap ℂ KK (1 - c)) = -(aK - algebraMap ℂ KK c) := by
    rw [map_sub, AlgEquiv.commutes, PK_a, map_sub, map_one]
    ring
  let A : Option Bool → Subalgebra ℂ KK := fun i => match i with
    | none => A0
    | some true => Ap
    | some false => Am
  let B : Option Bool → Subalgebra ℂ KK := fun i => match i with
    | none => A0
    | some true => Am
    | some false => Ap
  have hAB : ∀ i, B i = (A i).map PK.toAlgHom := fun i => match i with
    | none => PK_A0.symm
    | some true => rfl
    | some false => PK_Am.symm
  have hf : ∀ i, IsFractionRing (A i) KK := fun i => match i with
    | none => A0_frac
    | some true => Ap_frac
    | some false => Am_frac
  let dX : (i : Option Bool) → Spec (CommRingCat.of (A i)) ⟶ X := fun i => match i with
    | none => d0
    | some true => dp
    | some false => dm
  let dY : (i : Option Bool) → Spec (CommRingCat.of (B i)) ⟶ X := fun i => match i with
    | none => d0
    | some true => dm
    | some false => dp
  have hdX : ∀ i, IsChart η (A i) (dX i) := fun i => match i with
    | none => h0
    | some true => hp
    | some false => hm
  have hdY : ∀ i, IsChart η (B i) (dY i) := fun i => match i with
    | none => h0
    | some true => hm
    | some false => hp
  obtain ⟨O, φ, hφo, hφ, hO, hpt⟩ := partialMap π π η η hη hη PK A B hAB hf dX dY hdX hdY
  have := hφo
  have hTO : T ⊆ O := by
    intro x hx
    have : x ∈ (O : Set X) := by
      rw [hO]
      rcases hT hx with (⟨P, -, rfl⟩ | ⟨P, -, rfl⟩) | ⟨P, -, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨none, P, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨some false, P, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨some true, P, rfl⟩
    exact this
  obtain ⟨d'⟩ := hd
  refine ⟨_, ?_, transport π π O φ hφ hTO d'⟩
  rintro _ ⟨o, ho, rfl⟩
  rcases hT ho with (⟨P, hP, hPo⟩ | ⟨P, hP, hPo⟩) | ⟨P, hP, hPo⟩
  · obtain ⟨P', h1, h2⟩ := t_lev_pt PK (hAB none)
      (sub_mem aK_mem_A0 (Subalgebra.algebraMap_mem _ _)) hθ P hP
    rw [hpt none P P' o hPo.symm h1]
    exact Or.inl (Or.inl ⟨P', h2, rfl⟩)
  · obtain ⟨P', h1, h2⟩ := t_lev_pt PK (hAB (some false))
      (sub_mem ham (Subalgebra.algebraMap_mem _ _)) hθ P hP
    rw [hpt (some false) P P' o hPo.symm h1]
    exact Or.inr ⟨P', h2, rfl⟩
  · obtain ⟨P', h1, h2⟩ := t_lev_pt PK (hAB (some true))
      (sub_mem aK_mem_Ap (Subalgebra.algebraMap_mem _ _)) hθ P hP
    rw [hpt (some true) P P' o hPo.symm h1]
    exact Or.inl (Or.inr ⟨P', h2, rfl⟩)

end t_curves


theorem t_chart_unique {K : Type} [Field K] [Algebra ℂ K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated π] (η : Spec (CommRingCat.of K) ⟶ X)
    {A : Subalgebra ℂ K} {e₁ e₂ : Spec (CommRingCat.of A) ⟶ X}
    (h₁ : IsChart η A e₁) (h₂ : IsChart η A e₂) : e₁ = e₂ := by
  have := isDominant_spec_of_injective A.val.toRingHom Subtype.val_injective
  have hU : Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ e₁ =
      Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ e₂ := by
    rw [h₁.2, h₂.2]
  refine ext_of_isDominant_of_isSeparated π ?_ _ hU
  exact ext_of_isDominant (Spec.map (CommRingCat.ofHom A.val.toRingHom))
    (by rw [← Category.assoc, ← Category.assoc, hU])


/-- Two charts through the same point see the same functions vanish there. -/
theorem t_val {K : Type} [Field K] [Algebra ℂ K] {X : Scheme.{0}}
    {η : Spec (CommRingCat.of K) ⟶ X} {A B : Subalgebra ℂ K}
    {d₁ : Spec (CommRingCat.of A) ⟶ X} {d₂ : Spec (CommRingCat.of B) ⟶ X}
    (h₁ : IsChart η A d₁) (h₂ : IsChart η B d₂) {x : K} (hxA : x ∈ A) (hxB : x ∈ B)
    {P : Spec (CommRingCat.of A)} {Q : Spec (CommRingCat.of B)} (h : d₁ P = d₂ Q)
    (hP : (⟨x, hxA⟩ : A) ∈ P.asIdeal) : (⟨x, hxB⟩ : B) ∈ Q.asIdeal := by
  have o1 := h₁.1
  have o2 := h₂.1
  let rA : Polynomial ℤ →+* A := Polynomial.eval₂RingHom (Int.castRingHom A) ⟨x, hxA⟩
  let rB : Polynomial ℤ →+* B := Polynomial.eval₂RingHom (Int.castRingHom B) ⟨x, hxB⟩
  let sA := Spec.map (CommRingCat.ofHom rA)
  let sB := Spec.map (CommRingCat.ofHom rB)
  let eA := Spec.map (CommRingCat.ofHom A.val.toRingHom)
  let eB := Spec.map (CommRingCat.ofHom B.val.toRingHom)
  have hA : IsDominant eA := isDominant_spec_of_injective A.val.toRingHom Subtype.val_injective
  have hr : A.val.toRingHom.comp rA = B.val.toRingHom.comp rB := by
    refine Polynomial.ringHom_ext (fun n => ?_) ?_
    · simp
    · simp [rA, rB]
  have hs : eA ≫ sA = eB ≫ sB := by
    simp only [eA, eB, sA, sB, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
  have key : pullback.fst d₁ d₂ ≫ sA = pullback.snd d₁ d₂ ≫ sB := by
    have : IsReduced (pullback d₁ d₂) := isReduced_of_isOpenImmersion (pullback.fst d₁ d₂)
    let t : Spec (CommRingCat.of K) ⟶ pullback d₁ d₂ :=
      pullback.lift eA eB (h₁.2.trans h₂.2.symm)
    have h1 : IsDominant (t ≫ pullback.fst d₁ d₂) := by
      rw [pullback.lift_fst]; exact hA
    have h2 : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t (pullback.fst d₁ d₂)
    refine ext_of_isDominant t ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hs]
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback P Q h
  have e : sA P = sB Q := by
    have := congrArg (fun f : pullback d₁ d₂ ⟶ _ => f z) key
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz1, hz2] at this
  have m1 : (Polynomial.X : Polynomial ℤ) ∈ (sA P).asIdeal := by
    change rA Polynomial.X ∈ P.asIdeal
    rwa [show rA Polynomial.X = ⟨x, hxA⟩ from Polynomial.eval₂_X _ _]
  rw [e] at m1
  change rB Polynomial.X ∈ Q.asIdeal at m1
  rwa [show rB Polynomial.X = ⟨x, hxB⟩ from Polynomial.eval₂_X _ _] at m1

/-- Two different constants cannot both be the value of `x` at a prime. -/
theorem t_two {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ K} (P : Ideal A)
    (hP : P.IsPrime) {x : K} {c c' : ℂ} (hc : c ≠ c') (h : x - algebraMap ℂ K c ∈ A)
    (h' : x - algebraMap ℂ K c' ∈ A) (m : (⟨_, h⟩ : A) ∈ P) (m' : (⟨_, h'⟩ : A) ∈ P) : False := by
  have e : (⟨_, h'⟩ : A) - ⟨_, h⟩ = algebraMap ℂ A (c - c') := by
    apply Subtype.ext
    change (x - algebraMap ℂ K c') - (x - algebraMap ℂ K c) = algebraMap ℂ K (c - c')
    rw [map_sub]; ring
  have hm : algebraMap ℂ A (c - c') ∈ P := e ▸ P.sub_mem m' m
  exact hP.ne_top (P.eq_top_of_isUnit_mem hm
    ((IsUnit.mk0 _ (sub_ne_zero.mpr hc)).map (algebraMap ℂ A)))

theorem t_levIn_disj {X : Scheme.{0}} {η : Spec (CommRingCat.of KK) ⟶ X} {A B : Subalgebra ℂ KK}
    {d₁ : Spec (CommRingCat.of A) ⟶ X} {d₂ : Spec (CommRingCat.of B) ⟶ X}
    (h₁ : IsChart η A d₁) (h₂ : IsChart η B d₂) (hB : aK ∈ B) {c c' : ℂ} (hc : c ≠ c') :
    Disjoint (t_levIn d₁ c) (t_levIn d₂ c') := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨P, ⟨h, hP⟩, rfl⟩ ⟨Q, ⟨h', hQ⟩, e⟩
  have hb : aK - algebraMap ℂ KK c ∈ B := sub_mem hB (Subalgebra.algebraMap_mem _ _)
  exact t_two Q.asIdeal Q.isPrime hc hb h' (t_val h₁ h₂ h hb e.symm hP) hQ

theorem t_aAm : aK ∈ Am := by
  have h1a : 1 - aK ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.2
  have h := sub_mem (one_mem Am) h1a
  rwa [sub_sub_cancel] at h

theorem t_disj {X : Scheme.{0}} {η : Spec (CommRingCat.of KK) ⟶ X}
    {d0 : Spec (CommRingCat.of A0) ⟶ X} {dp : Spec (CommRingCat.of Ap) ⟶ X}
    {dm : Spec (CommRingCat.of Am) ⟶ X}
    (h0 : IsChart η A0 d0) (hp : IsChart η Ap dp) (hm : IsChart η Am dm) {c c' : ℂ} (hc : c ≠ c') :
    Disjoint (t_lev d0 dp dm c) (t_lev d0 dp dm c') := by
  simp only [t_lev, Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨⟨⟨t_levIn_disj h0 h0 aK_mem_A0 hc, t_levIn_disj hp h0 aK_mem_A0 hc⟩,
      t_levIn_disj hm h0 aK_mem_A0 hc⟩,
    ⟨t_levIn_disj h0 hp aK_mem_Ap hc, t_levIn_disj hp hp aK_mem_Ap hc⟩,
      t_levIn_disj hm hp aK_mem_Ap hc⟩,
    ⟨t_levIn_disj h0 hm t_aAm hc, t_levIn_disj hp hm t_aAm hc⟩, t_levIn_disj hm hm t_aAm hc⟩

/-- A level point of a chart where `g` does not vanish is a level point of the smaller chart. -/
theorem t_up {X : Scheme.{0}} {η : Spec (CommRingCat.of KK) ⟶ X} {A : Subalgebra ℂ KK}
    {d : Spec (CommRingCat.of A) ⟶ X} (hd : IsChart η A d) {g : KK} (hg : g ∈ A) (hg0 : g ≠ 0)
    {c : ℂ} {P : Spec (CommRingCat.of A)} (h : aK - algebraMap ℂ KK c ∈ A)
    (hP : (⟨_, h⟩ : A) ∈ P.asIdeal) (hgP : (⟨g, hg⟩ : A) ∉ P.asIdeal) :
    d P ∈ t_levIn (Spec.map (CommRingCat.ofHom (locHom A g)) ≫ d) c := by
  obtain ⟨h1, h2⟩ := loc_chart hd hg hg0
  have hm : d P ∈ Set.range (Spec.map (CommRingCat.ofHom (locHom A g)) ≫ d) := by
    rw [h2]; exact ⟨P, hgP, rfl⟩
  obtain ⟨P', hP'⟩ := hm
  exact ⟨P', ⟨le_loc A g h, t_val hd h1 h (le_loc A g h) hP'.symm hP⟩, hP'⟩

theorem t_down {X : Scheme.{0}} {η : Spec (CommRingCat.of KK) ⟶ X} {A : Subalgebra ℂ KK}
    {d : Spec (CommRingCat.of A) ⟶ X} (hd : IsChart η A d) {g : KK} (hg : g ∈ A) (hg0 : g ≠ 0)
    (ha : aK ∈ A) {c : ℂ} :
    t_levIn (Spec.map (CommRingCat.ofHom (locHom A g)) ≫ d) c ⊆ t_levIn d c := by
  rintro _ ⟨P', ⟨h, hP⟩, rfl⟩
  have hA : aK - algebraMap ℂ KK c ∈ A := sub_mem ha (Subalgebra.algebraMap_mem _ _)
  exact ⟨Spec.map (CommRingCat.ofHom (locHom A g)) P',
    ⟨hA, t_val (loc_chart hd hg hg0).1 hd h hA (Scheme.Hom.comp_apply _ _ _) hP⟩,
    (Scheme.Hom.comp_apply _ _ _).symm⟩

/-- If `x + y z = a` with `x, y` in a prime where `a = c`, then `c = 0`. -/
theorem t_ne {A : Subalgebra ℂ KK} (P : Ideal A) (hPr : P.IsPrime) {c : ℂ} (hc : c ≠ 0)
    (h : aK - algebraMap ℂ KK c ∈ A) (hP : (⟨_, h⟩ : A) ∈ P) {x y z : KK} (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (e : x + y * z = aK) (mx : (⟨x, hx⟩ : A) ∈ P) (my : (⟨y, hy⟩ : A) ∈ P) : False := by
  have e0 : aK - algebraMap ℂ KK 0 = x + y * z := by rw [map_zero, sub_zero, e]
  have h' : aK - algebraMap ℂ KK 0 ∈ A := by rw [e0]; exact add_mem hx (mul_mem hy hz)
  have m' : (⟨_, h'⟩ : A) ∈ P := by
    have : (⟨_, h'⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ * ⟨z, hz⟩ := Subtype.ext e0
    rw [this]
    exact P.add_mem mx (P.mul_mem_right _ my)
  exact t_two P hPr hc h h' hP m'

theorem t_e0 {K : Type} [Field K] (q p a : K) : p * q + a + p * -q = a := by ring
theorem t_ep {K : Type} [Field K] {q : K} (hq : q ≠ 0) (p a : K) :
    p * q * -1 + -(p * q ^ 2 + a * q) * -q⁻¹ = a := by field_simp; ring
theorem t_eED {K : Type} [Field K] (u v a : K) :
    (1 + (1 - a) * u ^ 3 + u ^ 4 * v) * (1 + (1 - 2 * a) * u ^ 3 + u ^ 4 * v) = 1 + u *
      (u ^ 2 * ((1 - a) + u * v) + u ^ 2 * ((1 - 2 * a) + u * v) * (1 + (1 - a) * u ^ 3 + u ^ 4 * v)) := by
  ring

theorem t_gA0 : pK * qK + aK ∈ A0 := add_mem (mul_mem (mem3 _ _ _).2.1 (mem3 _ _ _).1) aK_mem_A0

/-- The five charts on which `sK` acts. -/
inductive t_I | i1 | i2 | i3 | i4 | i5

theorem t_stepS {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral X] [IsSeparated π] (η : Spec (CommRingCat.of KK) ⟶ X)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)))
    (d0 : Spec (CommRingCat.of A0) ⟶ X) (dp : Spec (CommRingCat.of Ap) ⟶ X)
    (dm : Spec (CommRingCat.of Am) ⟶ X)
    (h0 : IsChart η A0 d0) (hp : IsChart η Ap dp) (hm : IsChart η Am dm)
    (c : ℂ) (hc : c ≠ 0) (T : Set X) (hT : T ⊆ t_lev d0 dp dm c)
    (hd : Nonempty (Datum π T)) : ∃ T' ⊆ t_lev d0 dp dm (-c), Nonempty (Datum π T') := by
  have hθ : sK (aK - algebraMap ℂ KK (-c)) = -(aK - algebraMap ℂ KK c) := by
    rw [map_sub, AlgEquiv.commutes, sK_a, map_neg]
    ring
  have hpA : pK ∈ A0 := (mem3 _ _ _).2.1
  have hqA : qK ∈ A0 := (mem3 _ _ _).1
  have huA : qK⁻¹ ∈ Ap := (mem3 _ _ _).1
  have hfA : fK ∈ Ap := (mem3 _ _ _).2.1
  have hgA := pK_mem_Ap.1
  have hum : uM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).1
  have hvm : vM ∈ Am := by rw [Am_eq]; exact (mem3 _ _ _).2.1
  have hE := mul_mem EK_mem_Am.1 EK_mem_Am.2
  have hg0 : pK * qK ≠ 0 := mul_ne_zero pK_ne qK_ne
  have hE0 : EK * DK ≠ 0 := mul_ne_zero EK_ne DK_ne
  have huM0 : uM ≠ 0 := by rw [uM_eq]; exact neg_ne_zero.mpr (inv_ne_zero qK_ne)
  let e1 := Spec.map (CommRingCat.ofHom (locHom A0 pK)) ≫ d0
  let e2 := Spec.map (CommRingCat.ofHom (locHom A0 (pK * qK + aK))) ≫ d0
  let e3 := Spec.map (CommRingCat.ofHom (locHom Ap (pK * qK))) ≫ dp
  let e4 := Spec.map (CommRingCat.ofHom (locHom Ap fK)) ≫ dp
  let e5 := Spec.map (CommRingCat.ofHom (locHom Am (EK * DK))) ≫ dm
  have c1 : IsChart η _ e1 := (loc_chart h0 hpA pK_ne).1
  have c2 : IsChart η _ e2 := (loc_chart h0 t_gA0 gK_ne).1
  have c3 : IsChart η _ e3 := (loc_chart hp hgA hg0).1
  have c4 : IsChart η _ e4 := (loc_chart hp hfA fK_ne).1
  have c5 : IsChart η _ e5 := (loc_chart hm hE hE0).1
  have b0 := A0_frac
  have bp := Ap_frac
  have bm := Am_frac
  let A : t_I → Subalgebra ℂ KK := fun i => match i with
    | .i1 => loc A0 pK
    | .i2 => loc A0 (pK * qK + aK)
    | .i3 => loc Ap (pK * qK)
    | .i4 => loc Ap fK
    | .i5 => loc Am (EK * DK)
  let B : t_I → Subalgebra ℂ KK := fun i => match i with
    | .i1 => loc A0 pK
    | .i2 => loc Ap (pK * qK)
    | .i3 => loc A0 (pK * qK + aK)
    | .i4 => loc Ap fK
    | .i5 => loc Am (EK * DK)
  have hAB : ∀ i, B i = (A i).map sK.toAlgHom := fun i => match i with
    | .i1 => sK_loc_p.symm
    | .i2 => sK_loc_g.symm
    | .i3 => sK_loc_pq.symm
    | .i4 => sK_loc_f.symm
    | .i5 => sK_loc_ED.symm
  have hf : ∀ i, IsFractionRing (A i) KK := fun i => match i with
    | .i1 => loc_frac _ _
    | .i2 => loc_frac _ _
    | .i3 => loc_frac _ _
    | .i4 => loc_frac _ _
    | .i5 => loc_frac _ _
  let dX : (i : t_I) → Spec (CommRingCat.of (A i)) ⟶ X := fun i => match i with
    | .i1 => e1
    | .i2 => e2
    | .i3 => e3
    | .i4 => e4
    | .i5 => e5
  let dY : (i : t_I) → Spec (CommRingCat.of (B i)) ⟶ X := fun i => match i with
    | .i1 => e1
    | .i2 => e3
    | .i3 => e2
    | .i4 => e4
    | .i5 => e5
  have hdX : ∀ i, IsChart η (A i) (dX i) := fun i => match i with
    | .i1 => c1
    | .i2 => c2
    | .i3 => c3
    | .i4 => c4
    | .i5 => c5
  have hdY : ∀ i, IsChart η (B i) (dY i) := fun i => match i with
    | .i1 => c1
    | .i2 => c3
    | .i3 => c2
    | .i4 => c4
    | .i5 => c5
  have haA : ∀ i, aK ∈ A i := fun i => match i with
    | .i1 => le_loc _ _ aK_mem_A0
    | .i2 => le_loc _ _ aK_mem_A0
    | .i3 => le_loc _ _ aK_mem_Ap
    | .i4 => le_loc _ _ aK_mem_Ap
    | .i5 => le_loc _ _ t_aAm
  have hlow : ∀ i, t_levIn (dX i) (-c) ⊆ t_lev d0 dp dm (-c) := fun i => match i with
    | .i1 => fun x hx => Or.inl (Or.inl (t_down h0 hpA pK_ne aK_mem_A0 hx))
    | .i2 => fun x hx => Or.inl (Or.inl (t_down h0 t_gA0 gK_ne aK_mem_A0 hx))
    | .i3 => fun x hx => Or.inl (Or.inr (t_down hp hgA hg0 aK_mem_Ap hx))
    | .i4 => fun x hx => Or.inl (Or.inr (t_down hp hfA fK_ne aK_mem_Ap hx))
    | .i5 => fun x hx => Or.inr (t_down hm hE hE0 t_aAm hx)
  have r0 : ∀ x ∈ t_levIn d0 c, ∃ i, x ∈ t_levIn (dY i) c := by
    rintro _ ⟨P, ⟨h, hP⟩, rfl⟩
    by_cases k1 : (⟨pK, hpA⟩ : A0) ∈ P.asIdeal
    · by_cases k2 : (⟨pK * qK + aK, t_gA0⟩ : A0) ∈ P.asIdeal
      · exact (t_ne P.asIdeal P.isPrime hc h hP t_gA0 hpA (neg_mem hqA) (t_e0 _ _ _) k2 k1).elim
      · exact ⟨.i3, t_up h0 t_gA0 gK_ne h hP k2⟩
    · exact ⟨.i1, t_up h0 hpA pK_ne h hP k1⟩
  have rp : ∀ x ∈ t_levIn dp c, ∃ i, x ∈ t_levIn (dY i) c := by
    rintro _ ⟨P, ⟨h, hP⟩, rfl⟩
    by_cases k1 : (⟨pK * qK, hgA⟩ : Ap) ∈ P.asIdeal
    · by_cases k2 : (⟨fK, hfA⟩ : Ap) ∈ P.asIdeal
      · have hn : (-1 : KK) ∈ Ap := neg_mem (one_mem _)
        have k3 : (⟨pK * qK * -1, mul_mem hgA hn⟩ : Ap) ∈ P.asIdeal :=
          P.asIdeal.mul_mem_right ⟨-1, hn⟩ k1
        exact (t_ne P.asIdeal P.isPrime hc h hP (mul_mem hgA hn) hfA (neg_mem huA)
          (t_ep qK_ne _ _) k3 k2).elim
      · exact ⟨.i4, t_up hp hfA fK_ne h hP k2⟩
    · exact ⟨.i2, t_up hp hgA hg0 h hP k1⟩
  have rm : ∀ x ∈ t_levIn dm c, ∃ i, x ∈ t_levIn (dY i) c := by
    rintro _ ⟨P, ⟨h, hP⟩, rfl⟩
    by_cases k1 : (⟨EK * DK, hE⟩ : Am) ∈ P.asIdeal
    · by_cases k2 : (⟨uM, hum⟩ : Am) ∈ P.asIdeal
      · exfalso
        have h1 := one_mem Am
        have hz : uM ^ 2 * ((1 - aK) + uM * vM) + uM ^ 2 * ((1 - 2 * aK) + uM * vM) *
            (1 + (1 - aK) * uM ^ 3 + uM ^ 4 * vM) ∈ Am := by
          have h2 : (2 : KK) * aK ∈ Am := by rw [two_mul]; exact add_mem t_aAm t_aAm
          have w := mul_mem hum hvm
          have s1 := sub_mem h1 t_aAm
          have s2 := sub_mem h1 h2
          exact add_mem (mul_mem (pow_mem hum 2) (add_mem s1 w))
            (mul_mem (mul_mem (pow_mem hum 2) (add_mem s2 w))
              (add_mem (add_mem h1 (mul_mem s1 (pow_mem hum 3))) (mul_mem (pow_mem hum 4) hvm)))
        have e : (1 : Am) = ⟨EK * DK, hE⟩ - ⟨uM, hum⟩ * ⟨_, hz⟩ :=
          Subtype.ext (eq_sub_of_add_eq (t_eED uM vM aK).symm)
        exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (e ▸ P.asIdeal.sub_mem k1 (P.asIdeal.mul_mem_right _ k2)))
      · obtain ⟨u1, u2⟩ := loc_chart hm hum huM0
        obtain ⟨v1, v2⟩ := loc_chart h0 hqA qK_ne
        have hx : dm P ∈ d0 '' {P | (⟨qK, hqA⟩ : A0) ∉ P.asIdeal} := by
          rw [← v2, ← n_range π t_locAm u1 v1, u2]
          exact ⟨P, k2, rfl⟩
        obtain ⟨P0, -, hP0⟩ := hx
        have hA : aK - algebraMap ℂ KK c ∈ A0 :=
          sub_mem aK_mem_A0 (Subalgebra.algebraMap_mem _ _)
        exact r0 _ ⟨P0, ⟨hA, t_val hm h0 h hA hP0.symm hP⟩, hP0⟩
    · exact ⟨.i5, t_up hm hE hE0 h hP k1⟩
  have cov : ∀ x ∈ T, ∃ i, x ∈ t_levIn (dY i) c := by
    intro x hx
    rcases hT hx with (h | h) | h
    · exact r0 x h
    · exact rp x h
    · exact rm x h
  obtain ⟨O, φ, hφo, hφ, hO, hpt⟩ := partialMap π π η η hη hη sK A B hAB hf dX dY hdX hdY
  have := hφo
  have hTO : T ⊆ O := by
    intro x hx
    obtain ⟨i, P, -, hP⟩ := cov x hx
    have : x ∈ (O : Set X) := by
      rw [hO]; exact Set.mem_iUnion.mpr ⟨i, P, hP⟩
    exact this
  obtain ⟨d'⟩ := hd
  refine ⟨_, ?_, transport π π O φ hφ hTO d'⟩
  rintro _ ⟨o, ho, rfl⟩
  obtain ⟨i, P, hP, hPo⟩ := cov _ ho
  obtain ⟨P', h1, h2⟩ := t_lev_pt sK (hAB i)
    (sub_mem (haA i) (Subalgebra.algebraMap_mem _ _)) hθ P hP
  rw [hpt i P P' o hPo.symm h1]
  exact hlow i ⟨P', h2, rfl⟩

theorem curves {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral X] [IsSeparated π] (η : Spec (CommRingCat.of KK) ⟶ X)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ KK)))
    (d0 : Spec (CommRingCat.of A0) ⟶ X) (dp : Spec (CommRingCat.of Ap) ⟶ X)
    (dm : Spec (CommRingCat.of Am) ⟶ X)
    (h0 : IsChart η A0 d0) (hp : IsChart η Ap dp) (hm : IsChart η Am dm) :
    ∃ S : ℕ → Set X, (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ ∀ k, Nonempty (Datum π (S k)) := by
  have key : ∀ n : ℕ, ∃ T ⊆ t_lev d0 dp dm (n : ℂ), Nonempty (Datum π T) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact t_base π η hη d0 dp dm h0 hp
    | succ n ih =>
      obtain ⟨T, hT, hd⟩ := ih
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero] at hT
        obtain ⟨T', h1, h2⟩ := t_stepP π η hη d0 dp dm h0 hp hm 0 T hT hd
        refine ⟨T', ?_, h2⟩
        rw [show ((0 + 1 : ℕ) : ℂ) = 1 - 0 by norm_num]
        exact h1
      · obtain ⟨T1, h1, d1⟩ := t_stepS π η hη d0 dp dm h0 hp hm n
          (Nat.cast_ne_zero.mpr hn.ne') T hT hd
        obtain ⟨T2, h2, d2⟩ := t_stepP π η hη d0 dp dm h0 hp hm (-n) T1 h1 d1
        refine ⟨T2, ?_, d2⟩
        rw [show ((n + 1 : ℕ) : ℂ) = 1 - -(n : ℂ) by push_cast; ring]
        exact h2
  choose S hS hd using key
  exact ⟨S, fun i j hij => Disjoint.mono (hS i) (hS j)
    (t_disj h0 hp hm (Nat.cast_injective.ne hij)), hd⟩

theorem final : ¬ everyTowerStabilizes ℂ := by
  obtain ⟨X, π, η, hX, hp, hproj, hη, ⟨d0, h0⟩, ⟨dp, h1⟩, ⟨dm, h2⟩⟩ := threefold
  have := hp
  have := hX.1
  obtain ⟨S, hS, hd⟩ := curves π η hη d0 dp dm h0 h1 h2
  exact tower π hX hproj S hS hd

end OMA.T501788

theorem OMA.solution : type_of% @OMA.S_mo_501788.main :=
  OMA.T501788.final
