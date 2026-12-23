import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

-- Step Erdos597.erdos_597.variants.baumgartner.R1.H3: hypothesis H3 of reduction Erdos597.erdos_597.variants.baumgartner.R1
-- Credit: @lennyRug
-- H3 := let W := (ω_ 1 : Ordinal.{0}).ToType   ∀ (r : ℕ ↪ W) (S : ℕ → Set W), (∀ i, ¬ (S i).Countable) →     ∃ c : (ℕ × W) ↪ W, (∀ i x, c (i,x) ∈ S i) ∧ ∀ i j x, r i < c (j,x)  private theorem thin_sequence {D : Type} (f : ℕ → D) :     ∃ e : ℕ ↪ ℕ, (∃ a, ∀ i, f (e i)=a) ∨ Injective (f ∘ e) := by   classical   by_cases large : (range f).Infinite   · let r := large.natEmbedding (range f)     choose idx heq using fun i => (r i).property     have injval : Injective (fun i => f (idx i)) := by       intro i j eq       exact r.injective (Subtype.ext ((heq i).symm.trans (eq.trans (heq j))))     exact ⟨⟨idx,fun _ _ h => injval (congrArg f h)⟩,Or.inr injval⟩   · have fin : (range f).Finite := not_not.mp large     have fiber : ∃ a, {i | f i=a}.Infinite := by       by_contra! small       apply infinite_univ (α:=ℕ)       apply (fin.biUnion (fun a _ => small a)).subset       exact fun i _ => mem_iUnion.mpr ⟨f i,mem_iUnion.mpr ⟨⟨i,rfl⟩,rfl⟩⟩     obtain ⟨a,inf⟩ := fiber     let e := inf.natEmbedding {i | f i=a}     exact ⟨e.trans (Embedding.subtype _),Or.inl ⟨a,fun i => (e i).property⟩⟩   private theorem exists_orderIso {A B : Type} [LinearOrder A] [LinearOrder B]     [WellFoundedLT A] [WellFoundedLT B] (same : typeLT A = typeLT B) : Nonempty (A ≃o B) :=   ⟨OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp same))⟩

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H3 := by
  intro r S hS
  have hIio : ∀ w : (Ordinal.omega 1 : Ordinal.{0}).ToType, (Set.Iio w).Countable := by
    intro w
    rw [Cardinal.countable_iff_lt_aleph_one]
    have h := Cardinal.mk_Iio_lt w (by
      rw [Cardinal.mk_toType, Ordinal.type_toType, Ordinal.card_omega, Cardinal.ord_aleph])
    rw [Cardinal.mk_toType, Ordinal.card_omega] at h
    exact h
  have hIic : ∀ w : (Ordinal.omega 1 : Ordinal.{0}).ToType, (Set.Iic w).Countable := by
    intro w
    rw [← Set.Iio_insert]
    exact (hIio w).insert w
  have hD : (⋃ n, Set.Iic (r n)).Countable := Set.countable_iUnion (fun n => hIic (r n))
  obtain ⟨R, hR⟩ : ∃ R : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType → ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType → Prop,
      R = fun a b => a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := ⟨_, rfl⟩
  have hwf : WellFounded R := by
    have h0 : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (Prod.swap : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType → (Ordinal.omega 1 : Ordinal.{0}).ToType × ℕ)) :=
      InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
    refine Subrelation.wf ?_ h0
    intro a b h
    rw [hR] at h
    exact Prod.lex_def.mpr h
  have hRc : ∀ a : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType, {b | R b a}.Countable := by
    intro a
    refine ((Set.countable_univ (α := ℕ)).prod (hIic a.2)).mono ?_
    intro b hb
    rw [Set.mem_setOf_eq, hR] at hb
    refine ⟨Set.mem_univ _, ?_⟩
    rcases hb with hb | ⟨hb, _⟩
    · exact le_of_lt hb
    · exact le_of_eq hb
  have hex : ∀ (a : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType) (prev : (b : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType) → R b a → (Ordinal.omega 1 : Ordinal.{0}).ToType),
      ∃ y : (Ordinal.omega 1 : Ordinal.{0}).ToType, y ∈ S a.1 ∧ (∀ n, r n < y) ∧ ∀ b (hb : R b a), prev b hb ≠ y := by
    intro a prev
    by_contra hne
    haveI : Countable {b | R b a} := (hRc a).to_subtype
    have hsub : S a.1 ⊆ (⋃ n, Set.Iic (r n)) ∪
        Set.range (fun b : {b | R b a} => prev b.1 b.2) := by
      intro y hy
      by_contra hny
      apply hne
      refine ⟨y, hy, ?_, ?_⟩
      · intro n
        by_contra hlt
        exact hny (Or.inl (Set.mem_iUnion.mpr ⟨n, not_lt.mp hlt⟩))
      · intro b hb heq
        exact hny (Or.inr ⟨⟨b, hb⟩, heq⟩)
    exact hS a.1 ((hD.union (Set.countable_range _)).mono hsub)
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType → (Ordinal.omega 1 : Ordinal.{0}).ToType,
      ∀ a, g a = Classical.choose (hex a (fun b _ => g b)) :=
    ⟨hwf.fix (fun a prev => Classical.choose (hex a prev)), fun a => WellFounded.fix_eq _ _ a⟩
  have hg : ∀ a : ℕ × (Ordinal.omega 1 : Ordinal.{0}).ToType, g a ∈ S a.1 ∧ (∀ n, r n < g a) ∧ ∀ b, R b a → g b ≠ g a := by
    intro a
    have h := Classical.choose_spec (hex a (fun b _ => g b))
    rw [← hgdef a] at h
    exact h
  have hinj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hRab : R a b ∨ R b a := by
      rw [hR]
      rcases lt_trichotomy a.2 b.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases lt_trichotomy a.1 b.1 with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact absurd (Prod.ext h' h) hne
        · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
      · exact Or.inr (Or.inl h)
    rcases hRab with h | h
    · exact (hg b).2.2 a h hab
    · exact (hg a).2.2 b h hab.symm
  exact ⟨⟨g, hinj⟩, fun i x => (hg (i, x)).1, fun i j x => (hg (j, x)).2.1 i⟩
