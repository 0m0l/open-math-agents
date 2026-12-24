import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

/-! Full unconditional proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H1` (all `n >= 20`)
via the 1-shared-color star extension and 3-tier Galvin kernel orientation. -/


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2

private def directs {α β : Type*} (rank : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ rank f < rank e) ∨ (e.2 = f.2 ∧ rank e < rank f)

private theorem kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (rank : α × β → ℕ)
    (hr : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs rank e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs rank e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → rank e ≤ rank f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ rank f < rank e
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, hlt.trans h'⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          have hdiff := hr e (hTE (hA he)) f (hTE (hA hf)) hne hadj
          rcases hadj with h | h
          · have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S rank ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr e (hTE he) f (hTE hfT) hne (Or.inl hfe.symm)
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

private theorem color_from_rank {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (rank : α × β → ℕ) (defaultColor : γ)
    (hr : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs rank e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs rank e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel E rank hr W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        have hls : ∀ f ∈ R, (R.filter (directs rank f)).card < ((ls f).erase a).card := by
          intro f hf
          have hfT := hR hf
          have hsub := Finset.filter_subset_filter (directs rank f) hR
          have hle := Finset.card_le_card hsub
          by_cases hfa : a ∈ ls f
          · obtain ⟨g, hg, hd⟩ := hkd f (Finset.mem_filter.mpr ⟨hfT, hfa⟩)
              (Finset.mem_sdiff.mp hf).2
            have hgn : g ∉ R.filter (directs rank f) := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hg
            have hinc := Finset.card_le_card
              (Finset.insert_subset (Finset.mem_filter.mpr ⟨hKT hg, hd⟩) hsub)
            rw [Finset.card_insert_of_notMem hgn] at hinc
            rw [Finset.card_erase_of_mem hfa]
            have := hs f hfT
            omega
          · rw [Finset.erase_eq_of_notMem hfa]
            exact hle.trans_lt (hs f hfT)
        obtain ⟨c, hcl, hcp⟩ :=
          ih R (hR.trans hTE) hRc (fun f => (ls f).erase a) hls
        let c' (f : α × β) := if f ∈ K then a else c f
        refine ⟨c', ?_, ?_⟩
        · intro f hf
          by_cases hk : f ∈ K
          · simpa [c', hk] using (Finset.mem_filter.mp (hKW hk)).2
          · simpa [c', hk] using
              (Finset.mem_erase.mp (hcl f (Finset.mem_sdiff.mpr ⟨hf, hk⟩))).2
        · intro f hf g hg hne hadj
          by_cases hfK : f ∈ K <;> by_cases hgK : g ∈ K
          · exact (hki f hfK g hgK hne hadj).elim
          · simp only [c', if_pos hfK, if_neg hgK]
            exact (Finset.mem_erase.mp (hcl g (Finset.mem_sdiff.mpr ⟨hg, hgK⟩))).1.symm
          · simp only [c', if_neg hfK, if_pos hgK]
            exact (Finset.mem_erase.mp (hcl f (Finset.mem_sdiff.mpr ⟨hf, hfK⟩))).1
          · simp only [c', if_neg hfK, if_neg hgK]
            exact hcp f (Finset.mem_sdiff.mpr ⟨hf, hfK⟩)
              g (Finset.mem_sdiff.mpr ⟨hg, hgK⟩) hne hadj
      · have ht' := Finset.not_nonempty_iff_eq_empty.mp ht
        exact ⟨fun _ => defaultColor, by simp [ht'], by simp [ht']⟩
  exact aux E.card E (Finset.Subset.refl _) le_rfl lists hl

/-- Tiered Galvin list-edge-coloring: if `rank` is a proper `d`-edge-coloring of `E`
such that every `e ∈ E` satisfies `s e.1 ≤ rank e` and `rank e + t e.2 < d`,
and `d ≤ (lists e).card + s e.1 + t e.2`, then `E` is properly list-edge-colorable. -/
private theorem color_from_rank_tiers {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (d : ℕ) (rank : α × β → ℕ)
    (s : α → ℕ) (t : β → ℕ) (defaultColor : γ) (lists : α × β → Finset γ)
    (hproper : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f)
    (hs : ∀ e ∈ E, s e.1 ≤ rank e)
    (ht : ∀ e ∈ E, rank e + t e.2 < d)
    (hlist : ∀ e ∈ E, d ≤ (lists e).card + s e.1 + t e.2) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  refine color_from_rank E rank defaultColor hproper lists (fun e he => ?_)
  let O := E.filter (directs rank e)
  have hi : Set.InjOn rank (O : Set (α × β)) := by
    intro f hf g hg hEq
    by_contra hne
    obtain ⟨hfE, hfD⟩ := Finset.mem_filter.mp (show f ∈ O from hf)
    obtain ⟨hgE, hgD⟩ := Finset.mem_filter.mp (show g ∈ O from hg)
    rcases hfD with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩ <;>
      rcases hgD with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · exact hproper f hfE g hgE hne (Or.inl (hf1.symm.trans hg1)) hEq
    · omega
    · omega
    · exact hproper f hfE g hgE hne (Or.inr (hf1.symm.trans hg1)) hEq
  let P := (Finset.Ico (s e.1) (d - t e.2)).erase (rank e)
  have hre : rank e ∈ Finset.Ico (s e.1) (d - t e.2) := by
    rw [Finset.mem_Ico]
    have h1 := hs e he
    have h2 := ht e he
    omega
  have hsub : O.image rank ⊆ P := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hfE, hfD⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · rcases hfD with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rcases hfD with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [h1]; exact hs f hfE
      · have := hs e he; omega
    · rcases hfD with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := ht e he; omega
      · have := ht f hfE; rw [← h1] at this; omega
  have hIc := Finset.card_image_of_injOn hi
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hre, Nat.card_Ico, hIc] at hle
  have h1 := hs e he
  have h2 := ht e he
  have h3 := hlist e he
  change O.card < (lists e).card
  omega

private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e => e.1 = x)

private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e => e.2 = y)

private def isMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f

private theorem card_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) (hmap : ∀ a ∈ S, f a ∈ T) :
    S.card ≤ T.card ∧ (S.card = T.card → ∀ b ∈ T, ∃ a ∈ S, f a = b) := by
  classical
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hmap a ha
  have hc := Finset.card_image_of_injOn hinj
  refine ⟨hc ▸ Finset.card_le_card hsub, ?_⟩
  intro he b hb
  have heq : S.image f = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Finset.mem_image.mp (heq.symm ▸ hb)

private theorem row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (x : α) :
    (row E x).card ≤ Y.card ∧
      ((row E x).card = Y.card → ∀ y ∈ Y, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (row E x) Y Prod.snd
    (fun a ha b hb h => Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).2)
  refine ⟨hle, fun hc y hy => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hw⟩ := hall hc y hy
  obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp

private theorem col_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (y : β) :
    (col E y).card ≤ X.card ∧
      ((col E y).card = X.card → ∀ x ∈ X, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (col E y) X Prod.fst
    (fun a ha b hb h => Prod.ext h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).1)
  refine ⟨hle, fun hc x hx => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hv⟩ := hall hc x hx
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp

private theorem row_sdiff_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E M : Finset (α × β)} (hME : M ⊆ E) (x : α) :
    (row (E \ M) x).card = (row E x).card - (row M x).card := by
  have heq : row (E \ M) x = row E x \ row M x := by
    ext e; simp only [row, Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq]
  exact Finset.card_sdiff_of_subset (show row M x ⊆ row E x from Finset.filter_subset_filter _ hME)

private theorem col_sdiff_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E M : Finset (α × β)} (hME : M ⊆ E) (y : β) :
    (col (E \ M) y).card = (col E y).card - (col M y).card := by
  have heq : col (E \ M) y = col E y \ col M y := by
    ext e; simp only [col, Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq]
  exact Finset.card_sdiff_of_subset (show col M y ⊆ col E y from Finset.filter_subset_filter _ hME)

/-- Build a matching covering `S ⊆ X` into `Y` from an injective map `f : S → Y`. -/
private theorem matching_of_inj_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (S : Finset α)
    (f : S → β) (hf_mem : ∀ x : S, (x.1, f x) ∈ E) (hf_inj : Function.Injective f) :
    ∃ M ⊆ E, isMatching M ∧
      (∀ x ∈ S, ∃ e ∈ M, e.1 = x) ∧
      (∀ e ∈ M, e.1 ∈ S) ∧
      (∀ y, (∃ e ∈ M, e.2 = y) ↔ ∃ x : S, f x = y) := by
  let M : Finset (α × β) := S.attach.image (fun x => (x.1, f x))
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact hf_mem x
  · intro e he f' hf' hne hadj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hf'
    apply hne
    rcases hadj with h1 | h2
    · have : x = x' := Subtype.ext h1; subst this; rfl
    · have : x = x' := hf_inj h2; subst this; rfl
  · intro x hx
    exact ⟨(x, f ⟨x, hx⟩), Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact x.2
  · intro y
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x.1, f x), Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- Build a matching covering `S ⊆ Y` into `X` from an injective map `f : S → X`. -/
private theorem matching_of_inj_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (S : Finset β)
    (f : S → α) (hf_mem : ∀ y : S, (f y, y.1) ∈ E) (hf_inj : Function.Injective f) :
    ∃ M ⊆ E, isMatching M ∧
      (∀ y ∈ S, ∃ e ∈ M, e.2 = y) ∧
      (∀ e ∈ M, e.2 ∈ S) ∧
      (∀ x, (∃ e ∈ M, e.1 = x) ↔ ∃ y : S, f y = x) := by
  let M : Finset (α × β) := S.attach.image (fun y => (f y, y.1))
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact hf_mem y
  · intro e he f' hf' hne hadj
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hf'
    apply hne
    rcases hadj with h1 | h2
    · have : y = y' := hf_inj h1; subst this; rfl
    · have : y = y' := Subtype.ext h2; subst this; rfl
  · intro y hy
    exact ⟨(f ⟨y, hy⟩, y), Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · intro e he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact y.2
  · intro x
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(f y, y.1), Finset.mem_image.mpr ⟨y, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- Hall matching from `S` into `T` where every `s ∈ S` has neighborhood `N s ⊆ T`. -/
private theorem hall_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : α → Finset β)
    (hhall : ∀ A ⊆ S, A.card ≤ (A.biUnion N).card) :
    ∃ f : S → β, (∀ x : S, f x ∈ N x.1) ∧ Function.Injective f := by
  classical
  have hcond : ∀ A : Finset S, A.card ≤ (A.biUnion fun x : S => N x.1).card := by
    intro A
    have himg : A.image Subtype.val ⊆ S := fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
    have hcard : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective A Subtype.val_injective
    have hbi : (A.image Subtype.val).biUnion N = A.biUnion (fun x : S => N x.1) := by
      ext b; simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨x, hxA, rfl⟩, hb⟩; exact ⟨x, hxA, hb⟩
      · rintro ⟨x, hxA, hb⟩; exact ⟨x.1, ⟨x, hxA, rfl⟩, hb⟩
    rw [← hcard, ← hbi]
    exact hhall (A.image Subtype.val) himg
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : S => N x.1)).mp hcond
  exact ⟨f, hfmem, hfinj⟩

end E19PairwiseBCollision


/- Part 3A: Linear-space setup, assembly bridge, grid helpers, and reserved matching lemmas. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def pairOf {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

private def U_of {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ B

private def LU_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase B).filter (fun e => 2 ≤ (e ∩ U_of B).card)

private def crossG {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ U_of B).filter (fun e => pairOf e ∈ L)

private def H2_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (LU_of L B).filter (fun a => a.card = 2)

private def T_of {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun a => v ∈ a)

private def Fhit_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun a => (a ∩ B).Nonempty)

private def hitB_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (y : Fin n) : ℕ :=
  (F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card

private def B0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 0)

private def B1_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 1)

private def B2_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 2)

private def D0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0)

private def C0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0 ∧ (T_of F y).card = (U_of B).card - 1)

private lemma mem_U_iff {n : ℕ} {B : Finset (Fin n)} {y : Fin n} : y ∈ U_of B ↔ y ∉ B := by
  simp [U_of]

private lemma card_U_add_card_B {n : ℕ} (B : Finset (Fin n)) : (U_of B).card + B.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma unique_block_of_two {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a c : Finset (Fin n)} (ha : a ∈ L) (hc : c ∈ L)
    {x y : Fin n} (hxy : x ≠ y) (hxa : x ∈ a) (hya : y ∈ a) (hxc : x ∈ c) (hyc : y ∈ c) :
    a = c := by
  by_contra hne
  have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ c := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr (by constructor <;> assumption)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h1
  have h2 := hlin a ha c hc hne
  omega

private lemma pair_mem_H2_disjoint {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (ha : a ∈ H2_of L B) : Disjoint a B := by
  obtain ⟨haLU, hacard⟩ := Finset.mem_filter.mp ha
  have h2 := (Finset.mem_filter.mp haLU).2
  have hsub : a ∩ U_of B ⊆ a := Finset.inter_subset_left
  have heq : a ∩ U_of B = a := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine Finset.disjoint_left.mpr fun x hxa hxB => ?_
  have := Finset.mem_inter.mp (heq.symm ▸ hxa)
  exact mem_U_iff.mp this.2 hxB

private lemma block_inter_B_add_inter_U {n : ℕ} (B a : Finset (Fin n)) :
    (a ∩ B).card + (a ∩ U_of B).card = a.card := by
  have hun : (a ∩ B) ∪ (a ∩ U_of B) = a := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, mem_U_iff]; tauto
  have hdisj : Disjoint (a ∩ B) (a ∩ U_of B) := Finset.disjoint_left.mpr fun x h1 h2 =>
    mem_U_iff.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma LU_inter_B_le_one {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (ha : a ∈ LU_of L B) : (a ∩ B).card ≤ 1 := by
  have haE := (Finset.mem_filter.mp ha).1
  exact hlin a (Finset.mem_erase.mp haE).2 B hB (Finset.mem_erase.mp haE).1

private lemma H2_mem_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z) :
    ({y, z} : Finset (Fin n)) ∈ H2_of L B ↔ ({y, z} : Finset (Fin n)) ∈ L := by
  constructor
  · intro h
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  · intro hL
    have hne : ({y, z} : Finset (Fin n)) ≠ B := fun h => mem_U_iff.mp hy (h ▸ Finset.mem_insert_self y {z})
    have hinter : ({y, z} : Finset (Fin n)) ∩ U_of B = {y, z} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl); exact ⟨Or.inl rfl, hy⟩; exact ⟨Or.inr rfl, hz⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hL⟩, ?_⟩, Finset.card_pair hyz⟩
    rw [hinter, Finset.card_pair hyz]

private lemma mem_LU_of_two_in_U {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (haL : a ∈ L) {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z)
    (hya : y ∈ a) (hza : z ∈ a) : a ∈ LU_of L B := by
  have hne : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ hya)
  have hsub : ({y, z} : Finset (Fin n)) ⊆ a ∩ U_of B := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hya, hy⟩
    · exact Finset.mem_inter.mpr ⟨hza, hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hyz] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, haL⟩, hc⟩

/-- Partition identity: for every `y ∈ U`, `∑_{a ∈ T(y)} (|a ∩ U| - 1) = |U| - 1`. -/
private lemma sum_T_card_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := by
  let F := LU_of L B
  let T := T_of F y
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U_of B).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2)
  have hbiu : T.biUnion (fun a => (a ∩ U_of B).erase y) = (U_of B).erase y := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨a, _, hwy, _, hwU⟩; exact ⟨hwy, hwU⟩
    · rintro ⟨hwy, hwU⟩
      obtain ⟨a, haL, hwa, hya⟩ := hcov w y hwy
      have haF : a ∈ F := mem_LU_of_two_in_U haL hwU hy hwy hwa hya
      exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya⟩, hwy, hwa, hwU⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiu, Finset.card_erase_of_mem hy] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hya : y ∈ a ∩ U_of B := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hy⟩
  exact (Finset.card_erase_of_mem hya).symm

private lemma deg_LU_u_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card ≤ (U_of B).card - 1 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  have hle : (T_of (LU_of L B) y).sum (fun _ => 1) ≤ (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) :=
    Finset.sum_le_sum fun a ha => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at hle
  exact hle

private lemma T_card_eq_u_sub_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card = (U_of B).card - 1 ↔
      ∀ a ∈ T_of (LU_of L B) y, (a ∩ U_of B).card = 2 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  constructor
  · intro heq a ha
    have hge : ∀ c ∈ T_of (LU_of L B) y, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
    have hlt : ¬ (2 ≤ (a ∩ U_of B).card - 1) := by
      intro h2
      have hsum_er : (T_of (LU_of L B) y).card - 1 ≤
          ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
        calc (T_of (LU_of L B) y).card - 1
            = ((T_of (LU_of L B) y).erase a).card := (Finset.card_erase_of_mem ha).symm
          _ = ((T_of (LU_of L B) y).erase a).sum (fun _ => 1) := by simp
          _ ≤ ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
              Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
      have hadd := Finset.add_sum_erase (T_of (LU_of L B) y) (fun c => (c ∩ U_of B).card - 1) ha
      omega
    have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    omega
  · intro hall
    have h1 : (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (T_of (LU_of L B) y).card := by
      calc (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1)
          = (T_of (LU_of L B) y).sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by rw [hall a ha]
        _ = (T_of (LU_of L B) y).card := by simp
    omega

/-- When `|T(y)| = u - 2`, there is a unique `a₀ ∈ T(y)` with `|a₀ ∩ U| = 3` and all other `a ∈ T(y)` have `|a ∩ U| = 2`. -/
private lemma T_card_eq_u_sub_two_structure {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) (hu2 : 2 ≤ (U_of B).card) (hT : (T_of (LU_of L B) y).card = (U_of B).card - 2) :
    ∃ a₀ ∈ T_of (LU_of L B) y, (a₀ ∩ U_of B).card = 3 ∧
      ∀ a ∈ T_of (LU_of L B) y, a ≠ a₀ → (a ∩ U_of B).card = 2 := by
  let T := T_of (LU_of L B) y
  have hsum : T.sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := sum_T_card_sub_one hlin hcov hy
  have hT' : T.card = (U_of B).card - 2 := hT
  have hge : ∀ c ∈ T, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
  have hex : ∃ a₀ ∈ T, 3 ≤ (a₀ ∩ U_of B).card := by
    by_contra hall
    push Not at hall
    have h1 : T.sum (fun a => (a ∩ U_of B).card - 1) = T.card := by
      calc T.sum (fun a => (a ∩ U_of B).card - 1)
          = T.sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by
            have := hall a ha; have := hge a ha; omega
        _ = T.card := by simp
    omega
  obtain ⟨a₀, ha₀, h3⟩ := hex
  have hadd := Finset.add_sum_erase T (fun c => (c ∩ U_of B).card - 1) ha₀
  have hsum_er : T.card - 1 ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc T.card - 1 = (T.erase a₀).card := (Finset.card_erase_of_mem ha₀).symm
      _ = (T.erase a₀).sum (fun _ => 1) := by simp
      _ ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have h3eq : (a₀ ∩ U_of B).card = 3 := by omega
  refine ⟨a₀, ha₀, h3eq, fun a ha hne => ?_⟩
  have ha_er : a ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hne, ha⟩
  have hadd2 := Finset.add_sum_erase (T.erase a₀) (fun c => (c ∩ U_of B).card - 1) ha_er
  have hsum_er2 : (T.erase a₀).card - 1 ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc (T.erase a₀).card - 1 = ((T.erase a₀).erase a).card := (Finset.card_erase_of_mem ha_er).symm
      _ = ((T.erase a₀).erase a).sum (fun _ => 1) := by simp
      _ ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  have hce : (T.erase a₀).card = T.card - 1 := Finset.card_erase_of_mem ha₀
  have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hce_pos : 1 ≤ (T.erase a₀).card := Finset.card_pos.mpr ⟨a, ha_er⟩
  omega

/-- Exact column degree in `G`: `|col G y| + hitB y = |B|`. -/
private lemma col_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (col (crossG L B) y).card + hitB_of (LU_of L B) B y = B.card := by
  let F := LU_of L B
  let G := crossG L B
  let B_miss := B.filter (fun x => (x, y) ∉ G)
  let B_hit := B.filter (fun x => (x, y) ∈ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun x => (x, y) ∈ G)
  have hcol_eq : (col G y).card = B_hit.card := by
    have himg : B_hit.image (fun x => (x, y)) = col G y := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, B_hit, col]
      constructor
      · rintro ⟨x, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hey⟩
        have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
        exact ⟨e.1, ⟨hxB, hey ▸ hG⟩, Prod.ext rfl hey.symm⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hmiss_eq : B_miss.card = hitB_of F B y := by
    let Fhit_y := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
    refine Finset.card_bij (fun x hx => (hcov x y (fun h => mem_U_iff.mp hy (h ▸ (Finset.mem_filter.mp hx).1))).choose)
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxB, hnG⟩ := Finset.mem_filter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have ha := (hcov x y hxy).choose_spec
      set a := (hcov x y hxy).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ ha.2.2)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a ha.1 B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨ha.2.2, hy⟩⟩
        by_contra hlt
        have hcB : (a ∩ B).card = 1 := by omega
        have hcU : (a ∩ U_of B).card = 1 := by omega
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact ha.2.1; exact ha.2.2
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hy⟩, hpair ▸ ha.1⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, ha.1⟩, h2U⟩,
        ha.2.2, ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁B := (Finset.mem_filter.mp hx₁).1
      have hx₂B := (Finset.mem_filter.mp hx₂).1
      have h1 := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose_spec
      have h2 := (hcov x₂ y (fun h => mem_U_iff.mp hy (h ▸ hx₂B))).choose_spec
      set a := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ h1.2.2)
      have hle1 := hlin a h1.1 B hB haB
      have h1m : x₁ ∈ a ∩ B := Finset.mem_inter.mpr ⟨h1.2.1, hx₁B⟩
      have h2m : x₂ ∈ a ∩ B := Finset.mem_inter.mpr ⟨heq ▸ h2.2.1, hx₂B⟩
      exact Finset.card_le_one.mp hle1 _ h1m _ h2m
    · intro a ha
      obtain ⟨haF, hya, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxa, hxB⟩ := Finset.mem_inter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      have hnG : (x, y) ∉ G := by
        intro hG
        have hpL := (Finset.mem_filter.mp hG).2
        have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
        have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hnG⟩, ?_⟩
      have hsp := (hcov x y hxy).choose_spec
      exact unique_block_of_two hlin hsp.1 haL hxy hsp.2.1 hsp.2.2 hxa hya
  rw [hcol_eq, ← hmiss_eq]
  exact hpart

/-- Exact row degree in `G`: `|row G x| + ∑_{a ∈ T(x)} |a ∩ U| = |U|`. -/
private lemma row_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) = (U_of B).card := by
  let F := LU_of L B
  let G := crossG L B
  let U_hit := (U_of B).filter (fun y => (x, y) ∈ G)
  let U_miss := (U_of B).filter (fun y => (x, y) ∉ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := U_of B) (fun y => (x, y) ∈ G)
  have hrow_eq : (row G x).card = U_hit.card := by
    have himg : U_hit.image (fun y => (x, y)) = row G x := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, U_hit, row]
      constructor
      · rintro ⟨y, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hex⟩
        have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).2
        exact ⟨e.2, ⟨hyU, hex ▸ hG⟩, Prod.ext hex.symm rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hdisj : (T_of F x : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U_of B) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun y hya hyc => ?_
    have hyU := (Finset.mem_inter.mp hya).2
    have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hxy (Finset.mem_filter.mp ha).2 (Finset.mem_inter.mp hya).1
      (Finset.mem_filter.mp hc).2 (Finset.mem_inter.mp hyc).1)
  have hbiu : (T_of F x).biUnion (fun a => a ∩ U_of B) = U_miss := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, U_miss]
    constructor
    · rintro ⟨a, haT, hya, hyU⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      have haF := (Finset.mem_filter.mp haT).1
      have hxa := (Finset.mem_filter.mp haT).2
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      refine ⟨hyU, fun hG => ?_⟩
      have hpL := (Finset.mem_filter.mp hG).2
      have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
        (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hadd := block_inter_B_add_inter_U B a
      have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
      have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
      omega
    · rintro ⟨hyU, hnG⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
      have haB : a ≠ B := fun h => mem_U_iff.mp hyU (h ▸ hya)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a haL B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyU⟩⟩
        by_contra hlt
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hxa; exact hya
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyU⟩, hpair ▸ haL⟩)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, hxa⟩, hya, hyU⟩
  have hsum_eq : (T_of F x).sum (fun a => (a ∩ U_of B).card) = U_miss.card := by
    rw [← hbiu, Finset.card_biUnion hdisj]
  rw [hrow_eq, hsum_eq]
  exact hpart

private lemma row_crossG_le_sub_two_mul {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + 2 * (T_of (LU_of L B) x).card ≤ (U_of B).card := by
  have h := row_crossG_card hB hlin hcov hx
  have hle : 2 * (T_of (LU_of L B) x).card ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) := by
    calc 2 * (T_of (LU_of L B) x).card
        = (T_of (LU_of L B) x).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  omega

private lemma B0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B0_of (LU_of L B) B) {y : Fin n} (hy : y ∈ U_of B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hxB, hx0⟩ := Finset.mem_filter.mp hx
  have h := row_crossG_card hB hlin hcov hxB
  have hTempty : T_of (LU_of L B) x = ∅ := Finset.card_eq_zero.mp hx0
  rw [hTempty, Finset.sum_empty, add_zero] at h
  exact (row_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) x).2 h y hy

private lemma D0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ D0_of (LU_of L B) B) {x : Fin n} (hx : x ∈ B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hyU, hy0⟩ := Finset.mem_filter.mp hy
  have h := col_crossG_card hB hsize hlin hcov hyU
  rw [hy0, add_zero] at h
  exact (col_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) y).2 h x hx

/-- Partition of `B` into `B0 ⊔ B1 ⊔ B2` when `deg_F(x) ≤ 2` for all `x ∈ B`. -/
private lemma card_B_partition {n : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hdb : ∀ x ∈ B, (T_of F x).card ≤ 2) :
    (B0_of F B).card + (B1_of F B).card + (B2_of F B).card = B.card := by
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hun]

/-- Double counting `F_hit` by `B`: `|F_hit| = ∑_{x ∈ B} |T(x)| = |B1| + 2 * |B2|`. -/
private lemma card_Fhit_eq_sum_B {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) :
    (Fhit_of (LU_of L B) B).card = B.sum (fun x => (T_of (LU_of L B) x).card) := by
  let F := LU_of L B
  have hdisj : (B : Set (Fin n)).PairwiseDisjoint (fun x => T_of F x) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
    have haF := (Finset.mem_filter.mp ha₁).1
    have hle1 := LU_inter_B_le_one hB hlin haF
    exact hne (Finset.card_le_one.mp hle1 _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, hx₁⟩) _
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂).2, hx₂⟩))
  have hbiu : B.biUnion (fun x => T_of F x) = Fhit_of F B := by
    ext a
    simp only [Finset.mem_biUnion, T_of, Fhit_of, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxB, haF, hxa⟩; exact ⟨haF, x, hxa, hxB⟩
    · rintro ⟨haF, x, hxa, hxB⟩; exact ⟨x, hxB, haF, hxa⟩
  rw [← hbiu, Finset.card_biUnion hdisj]

private lemma card_Fhit_eq_B1_add_two_B2 {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2) :
    (Fhit_of (LU_of L B) B).card = (B1_of (LU_of L B) B).card + 2 * (B2_of (LU_of L B) B).card := by
  let F := LU_of L B
  rw [card_Fhit_eq_sum_B hB hlin]
  have h01 : Disjoint (B0_of F B) (B1_of F B) := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have h012 : Disjoint (B0_of F B ∪ B1_of F B) (B2_of F B) := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hun : (B0_of F B ∪ B1_of F B) ∪ B2_of F B = B := by
    ext x; simp only [Finset.mem_union, B0_of, B1_of, B2_of, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h : (T_of F x).card ≤ 2 := hdb x hx
      have h3 : (T_of F x).card = 0 ∨ (T_of F x).card = 1 ∨ (T_of F x).card = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  have s0 : (B0_of F B).sum (fun x => (T_of F x).card) = 0 :=
    Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
  have s1 : (B1_of F B).sum (fun x => (T_of F x).card) = (B1_of F B).card := by
    calc (B1_of F B).sum (fun x => (T_of F x).card)
        = (B1_of F B).sum (fun _ => 1) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = (B1_of F B).card := by simp
  have s2 : (B2_of F B).sum (fun x => (T_of F x).card) = 2 * (B2_of F B).card := by
    calc (B2_of F B).sum (fun x => (T_of F x).card)
        = (B2_of F B).sum (fun _ => 2) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
      _ = 2 * (B2_of F B).card := by simp [mul_comm]
  calc B.sum (fun x => (T_of F x).card)
      = ((B0_of F B ∪ B1_of F B) ∪ B2_of F B).sum (fun x => (T_of F x).card) := by rw [hun]
    _ = (B0_of F B).sum (fun x => (T_of F x).card) + (B1_of F B).sum (fun x => (T_of F x).card) +
          (B2_of F B).sum (fun x => (T_of F x).card) := by rw [Finset.sum_union h012, Finset.sum_union h01]
    _ = (B1_of F B).card + 2 * (B2_of F B).card := by rw [s0, s1, s2, zero_add]

/-- Double counting `hitB` on `U \ D0`: `2 * |F_hit| ≤ ∑_{y ∈ U \ D0} hitB y`. -/
private lemma two_mul_Fhit_le_sum_hitB {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    2 * (Fhit_of (LU_of L B) B).card ≤ (U_of B \ D0_of (LU_of L B) B).sum (hitB_of (LU_of L B) B) := by
  let F := LU_of L B
  let Fh := Fhit_of F B
  let U1 := U_of B \ D0_of F B
  have h1 : 2 * Fh.card ≤ Fh.sum (fun a => (a ∩ U1).card) := by
    calc 2 * Fh.card = Fh.sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ Fh.sum (fun a => (a ∩ U1).card) := Finset.sum_le_sum fun a ha => by
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩⟩
          have h0 := (Finset.mem_filter.mp hyD).2
          have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          omega
        exact (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
  have h2 : Fh.sum (fun a => (a ∩ U1).card) = U1.sum (hitB_of F B) := by
    have lhs : Fh.sum (fun a => (a ∩ U1).card) = ((Fh ×ˢ U1).filter (fun p => p.2 ∈ p.1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp [Finset.mem_inter, and_comm]
    have rhs : U1.sum (hitB_of F B) = ((U1 ×ˢ Fh).filter (fun p => p.1 ∈ p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold hitB_of; congr 1; ext a; simp only [Fh, Fhit_of, Finset.mem_filter]; tauto
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        obtain ⟨hpP, hmem⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩)
      (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => by
        obtain ⟨hqP, hmem⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩, rfl⟩)
  exact h1.trans (le_of_eq h2)

/-- Pair-counting bound: any family `S ⊆ F_hit` disjoint from `Y_skip ⊆ U` satisfies
`2 * |S| ≤ m * (m - 1)` where `m = |(U \ D0) \ Y_skip|`. -/
private lemma two_mul_card_Fhit_disj_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) := by
  intro F Urem
  let S := (Fhit_of F B).filter (fun a => Disjoint a Y_skip)
  -- Each block a ∈ S has at least 2 distinct elements in Urem, hence at least 2 ordered pairs in Urem × Urem off-diagonal,
  -- and by hlin these ordered pairs are pairwise disjoint across a ∈ S!
  let pairs (a : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    ((a ∩ Urem) ×ˢ (a ∩ Urem)).filter (fun p => p.1 ≠ p.2)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun p hpa hpc => ?_
    obtain ⟨hpaP, hpne⟩ := Finset.mem_filter.mp hpa
    obtain ⟨hpcP, _⟩ := Finset.mem_filter.mp hpc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hpne
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpaP).2).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp hpcP).2).1)
  have hsub : S.biUnion pairs ⊆ (Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpP, hpne⟩ := Finset.mem_filter.mp hpa
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hpP).1).2,
       (Finset.mem_inter.mp (Finset.mem_product.mp hpP).2).2⟩, hpne⟩
  have hcard_off : ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card = Urem.card * (Urem.card - 1) := by
    have hdiag : ((Urem ×ˢ Urem).filter (fun p => p.1 = p.2)).card = Urem.card := by
      have himg : Urem.image (fun x => (x, x)) = (Urem ×ˢ Urem).filter (fun p => p.1 = p.2) := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hpart := Finset.card_filter_add_card_filter_not (s := Urem ×ˢ Urem) (fun p => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hpart
    cases h : Urem.card with
    | zero => rw [h] at hpart; simp at hpart ⊢; omega
    | succ k => rw [h] at hpart; simp [Nat.mul_succ, Nat.succ_mul] at hpart ⊢; omega
  have hge2 : ∀ a ∈ S, 2 ≤ (pairs a).card := by
    intro a ha
    obtain ⟨haFh, hadisj⟩ := Finset.mem_filter.mp ha
    obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
    have hsubU : a ∩ U_of B ⊆ a ∩ Urem := by
      intro y hy
      obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩,
        fun hyS => Finset.disjoint_left.mp hadisj hya hyS⟩⟩
      have h0 := (Finset.mem_filter.mp hyD).2
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ Urem).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsubU)
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ Urem).card)
    have hp2 : ({(y₁, y₂), (y₂, y₁)} : Finset (Fin n × Fin n)) ⊆ pairs a := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₂, hy₁⟩, hne.symm⟩
    have hc := Finset.card_le_card hp2
    rw [Finset.card_pair (fun h => hne (Prod.mk.inj h).1)] at hc
    exact hc
  calc 2 * S.card = S.sum (fun _ => 2) := by simp [mul_comm]
    _ ≤ S.sum (fun a => (pairs a).card) := Finset.sum_le_sum hge2
    _ = (S.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Urem ×ˢ Urem).filter (fun p => p.1 ≠ p.2)).card := Finset.card_le_card hsub
    _ = Urem.card * (Urem.card - 1) := hcard_off

/-- Corollary: `|F_hit| ≤ |Urem| * (|Urem| - 1) / 2 + ∑_{y ∈ Y_skip} hitB y`. -/
private lemma card_Fhit_le_rem_pairs_add_skip {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (Y_skip : Finset (Fin n)) :
    let F := LU_of L B
    let Urem := (U_of B \ D0_of F B) \ Y_skip
    (Fhit_of F B).card ≤ Urem.card * (Urem.card - 1) / 2 + Y_skip.sum (hitB_of F B) := by
  intro F Urem
  have h1 : 2 * ((Fhit_of F B).filter (fun a => Disjoint a Y_skip)).card ≤ Urem.card * (Urem.card - 1) :=
    two_mul_card_Fhit_disj_le (B := B) hlin Y_skip
  have hpart := Finset.card_filter_add_card_filter_not (s := Fhit_of F B) (fun a => Disjoint a Y_skip)
  have hhit : ((Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip)).card ≤ Y_skip.sum (hitB_of F B) := by
    have hsub : (Fhit_of F B).filter (fun a => ¬ Disjoint a Y_skip) ⊆
        Y_skip.biUnion (fun y => F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) := by
      intro a ha
      obtain ⟨haFh, hnd⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
      obtain ⟨y, hya, hyS⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  omega

/-- Every `y ∈ U \ D0` satisfies `hitB y ≤ |U \ D0| - 1`. -/
private lemma hitB_le_U_sdiff_D0_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B \ D0_of (LU_of L B) B) :
    hitB_of (LU_of L B) B y ≤ (U_of B \ D0_of (LU_of L B) B).card - 1 := by
  let F := LU_of L B
  let U1 := U_of B \ D0_of F B
  let S := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U1).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2.1
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2.1)
  have hge1 : ∀ a ∈ S, 1 ≤ ((a ∩ U1).erase y).card := by
    intro a ha
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
      intro w hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_inter.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨hwU, fun hwD => ?_⟩⟩
      have h0 := (Finset.mem_filter.mp hwD).2
      have hpos : 0 < hitB_of F B w := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hwa, haB⟩⟩
      omega
    have h2 : 2 ≤ (a ∩ U1).card := (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
    have her : ((a ∩ U1).erase y).card = (a ∩ U1).card - 1 := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hy⟩)
    omega
  have hsubU : S.biUnion (fun a => (a ∩ U1).erase y) ⊆ U1.erase y := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwy, hwi⟩ := Finset.mem_erase.mp hwa
    exact Finset.mem_erase.mpr ⟨hwy, (Finset.mem_inter.mp hwi).2⟩
  calc hitB_of F B y = S.sum (fun _ => 1) := by simp [hitB_of, S]
    _ ≤ S.sum (fun a => ((a ∩ U1).erase y).card) := Finset.sum_le_sum hge1
    _ = (S.biUnion (fun a => (a ∩ U1).erase y)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U1.erase y).card := Finset.card_le_card hsubU
    _ = U1.card - 1 := Finset.card_erase_of_mem hy

/-- Assembly bridge: given pairwise-disjoint `M ⊆ LU` disjoint from `B`, proper `d` on `LU \ M`,
and proper `cG` on `crossG` avoiding `d(R(x)) ∪ d(R(y))`, produces a proper `n`-coloring of `L`. -/
private theorem extend_from_coloring {n : ℕ} (hn : 1 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (M : Finset (Finset (Fin n))) (hMF : M ⊆ LU_of L B)
    (hMd : ∀ a ∈ M, Disjoint a B)
    (hMM : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → Disjoint a c)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B \ M, ∀ c ∈ LU_of L B \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (cG : Fin n × Fin n → Fin (n - 1))
    (hcGlist : ∀ e ∈ crossG L B,
      cG e ∉ ((LU_of L B \ M).filter (fun a => e.1 ∈ a)).image d ∪
             ((LU_of L B \ M).filter (fun a => e.2 ∈ a)).image d)
    (hcG : ∀ e ∈ crossG L B, ∀ f ∈ crossG L B, e ≠ f → adjacent e f → cG e ≠ cG f) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  let U := U_of B
  let F := LU_of L B
  let G := crossG L B
  have hxy : ∀ {x y : Fin n}, x ∈ B → y ∈ U → x ≠ y := fun hx hy h => mem_U_iff.mp hy (h ▸ hx)
  have hpairF : ∀ x ∈ B, ∀ y ∈ U, pairOf (x, y) ∉ F := by
    intro x hx y hy h
    have h2 : 2 ≤ (pairOf (x, y) ∩ U).card := (Finset.mem_filter.mp h).2
    have hsub : pairOf (x, y) ∩ U ⊆ {y} := by
      intro w hw
      obtain ⟨hwp, hwU⟩ := Finset.mem_inter.mp hw
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact (mem_U_iff.mp hwU hx).elim
      · exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hpairB : ∀ e ∈ G, pairOf e ≠ B := by
    intro e he h
    have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact mem_U_iff.mp hyU (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2))
  have hpairInj : ∀ e ∈ G, ∀ f ∈ G, pairOf e = pairOf f → e = f := by
    intro e he f hf h
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hf' := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have h₁ : e.1 ∈ pairOf f := h ▸ Finset.mem_insert_self _ _
    have h₂ : e.2 ∈ pairOf f := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2)) (h₂.resolve_left (hxy hf'.1 he'.2).symm)
  have hclass : ∀ a ∈ L, a ≠ B → a ∉ F → ∃ e ∈ G, a = pairOf e := by
    intro a ha hab haF
    have hcB := hlin a ha B hB hab
    have hcU : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact haF (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by change 2 ≤ (a ∩ U).card; omega⟩)
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have hs := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (a ∩ B).card = 1 by omega)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (a ∩ U).card = 1 by omega)
    have hxB := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hyU := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hxa := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
    have hya := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
    have hPair : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := by
        intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxa; exact hya
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [pairOf, Finset.card_pair (hxy hxB hyU)]; omega)).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, hPair ▸ ha⟩, hPair⟩
  let zero : Fin n := ⟨0, hn⟩
  let lift (a : Fin (n - 1)) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  have hLift : Function.Injective lift := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; change a.val + 1 = b.val + 1 at hv; omega)
  have hLiftZero : ∀ a, lift a ≠ zero := fun a h => by
    have hv := congrArg Fin.val h; change a.val + 1 = 0 at hv; omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a = B ∨ a ∈ M then zero
    else if a ∈ F then lift (d a)
    else if h : ∃ e ∈ G, a = pairOf e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a, a = B ∨ a ∈ M → color a = zero := fun a h => by simp [color, h]
  have hcolorF : ∀ a ∈ F \ M, color a = lift (d a) := by
    intro a ha
    obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp ha
    have haB : a ≠ B := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
    simp [color, haB, haM, haF]
  have hcolorG : ∀ e ∈ G, color (pairOf e) = lift (cG e) := by
    intro e he
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hnF := hpairF e.1 he'.1 e.2 he'.2
    have hn0 : ¬ (pairOf e = B ∨ pairOf e ∈ M) := fun h => h.elim (hpairB e he) (fun h => hnF (hMF h))
    have hex : ∃ f ∈ G, pairOf e = pairOf f := ⟨e, he, rfl⟩
    have hh := hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0, if_neg hnF, dif_pos hex, ← hh]
  have hkind : ∀ a ∈ L, (a = B ∨ a ∈ M) ∨ a ∈ F \ M ∨ ∃ e ∈ G, a = pairOf e := by
    intro a ha
    by_cases h : a = B ∨ a ∈ M
    · exact Or.inl h
    · by_cases hf : a ∈ F
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hf, fun hm => h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb => h (Or.inl hb)) hf))
  have hmix : ∀ a ∈ F \ M, ∀ e ∈ G, (a ∩ pairOf e).Nonempty → color a ≠ color (pairOf e) := by
    intro a ha e he hmeet h
    rw [hcolorF a ha, hcolorG e he] at h
    have hh := hLift h
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hwa, hwe⟩ := Finset.mem_inter.mp hw
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwe
    have hu' : d a ∈ ((F \ M).filter (fun c => e.1 ∈ c)).image d ∪
        ((F \ M).filter (fun c => e.2 ∈ c)).image d := by
      rcases hwe with hwe | hwe
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
    exact hcGlist e he (hh ▸ hu')
  refine ⟨fun a => color a.1, ?_⟩
  intro a c hac hmeet hcol
  have hne : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  change color a.1 = color c.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e, he, hae⟩ <;>
    rcases hkind c.1 c.2 with hc | hc | ⟨f, hf, hcf⟩
  · have hdisj : Disjoint a.1 c.1 := by
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hne (ha.trans hc.symm)).elim
      · exact ha.symm ▸ (hMd c.1 hc).symm
      · exact hc.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha c.1 hc hne
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha, hcolorF _ hc] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha, hcf, hcolorG _ hf] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · rw [hcolorF _ ha, hcolorF _ hc] at hcol; exact hd _ ha _ hc hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hcf ▸ hmeet) (hcf ▸ hcol)
  · rw [hae, hcolorG _ he, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · exact hmix _ hc e he (by rw [Finset.inter_comm, ← hae]; exact hmeet) (by rw [← hae]; exact hcol.symm)
  · rw [hae, hcf, hcolorG _ he, hcolorG _ hf] at hcol
    have hpne : e ≠ f := fun h => hne (hae.trans ((congrArg pairOf h).trans hcf.symm))
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    rw [hae] at hw₁; rw [hcf] at hw₂
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have h₁ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have h₂ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have hadj : adjacent e f := by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)

/-- Helper: vertex set covered by a matching `M ⊆ H₂`. -/
private def Vcov {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) := M.biUnion id

private lemma mem_Vcov_iff {n : ℕ} {M : Finset (Finset (Fin n))} {v : Fin n} :
    v ∈ Vcov M ↔ ∃ a ∈ M, v ∈ a := by
  simp [Vcov]

private lemma card_Vcov_two {n : ℕ} {M : Finset (Finset (Fin n))}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h2 : ∀ e ∈ M, e.card = 2) :
    (Vcov M).card = 2 * M.card := by
  rw [Vcov, Finset.card_biUnion hpd]
  calc M.sum (fun e => e.card) = M.sum (fun _ => 2) := Finset.sum_congr rfl h2
    _ = 2 * M.card := by simp [mul_comm]

private lemma matching_insert_pair {n : ℕ} {M : Finset (Finset (Fin n))} {u v : Fin n}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hu : u ∉ Vcov M) (hv : v ∉ Vcov M) :
    ((insert ({u, v} : Finset (Fin n)) M : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro a ha b hb hne
  have hdisj_new : ∀ c ∈ M, Disjoint ({u, v} : Finset (Fin n)) c := fun c hc =>
    Finset.disjoint_left.mpr fun w hw hwc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
      · exact hv (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact (hne rfl).elim
  · exact hdisj_new b hb'
  · exact (hdisj_new a ha').symm
  · exact hpd ha' hb' hne

/-- Given a pair `e ∈ M` with `e.card = 2`, extract its two distinct endpoints. -/
private lemma pair_eq_of_card_two {n : ℕ} {e : Finset (Fin n)} (h2 : e.card = 2) :
    ∃ a b : Fin n, a ≠ b ∧ e = {a, b} := Finset.card_eq_two.mp h2

/-- Short 25-line Dirac perfect matching lemma: if `V` has even cardinality and every `v ∈ V`
has `≥ |V| / 2` neighbors in `H` inside `V`, then `H` has a perfect matching on `V`. -/
private theorem dirac_perfect_matching {n : ℕ} (V : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (heven : Even V.card)
    (hdeg : ∀ v ∈ V, V.card ≤ 2 * (V.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ V ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands Finset.card hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ V := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv
    exact (hH2 e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2 e (hMH he)).1)
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  have hrem_add : (V \ Vcov M).card + (Vcov M).card = V.card := Finset.card_sdiff_add_card_eq_card hVcov_sub
  have hrem_pos : 0 < (V \ Vcov M).card := by
    have hlt : (Vcov M).card < V.card := by
      by_contra hge
      exact hnot (Finset.eq_of_subset_of_card_le hVcov_sub (by omega)).symm.subset
    omega
  have hrem_ge2 : 2 ≤ (V \ Vcov M).card := by
    obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (V \ Vcov M).card)
  obtain ⟨haV, haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbV, hbM⟩ := Finset.mem_sdiff.mp hb
  -- Every H-neighbor of a or b in V lies in Vcov M!
  have hna : ∀ w ∈ V, w ≠ a → ({a, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwa haw
    by_contra hwM
    let M' := insert ({a, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset haw hMH), matching_insert_pair hMpd haM hwM⟩
    have hnot_in : ({a, w} : Finset (Fin n)) ∉ M := fun hm => haM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  have hnb : ∀ w ∈ V, w ≠ b → ({b, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwb hbw
    by_contra hwM
    let M' := insert ({b, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbw hMH), matching_insert_pair hMpd hbM hwM⟩
    have hnot_in : ({b, w} : Finset (Fin n)) ∉ M := fun hm => hbM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  -- For every edge e ∈ M, |N(a) ∩ e| + |N(b) ∩ e| ≤ 2!
  let Na := V.filter (fun w => w ≠ a ∧ ({a, w} : Finset (Fin n)) ∈ H)
  let Nb := V.filter (fun w => w ≠ b ∧ ({b, w} : Finset (Fin n)) ∈ H)
  have hNa_sub : Na ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hna w hwV hne hmem
  have hNb_sub : Nb ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hnb w hwV hne hmem
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card ≤ 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    by_contra hgt
    have hno_aug : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Na → y ∈ Nb → False := by
      intro x y hxy hxNa hyNb
      have hax : ({a, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNa).2.2
      have hby : ({b, y} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hyNb).2.2
      have hxne : x ≠ y := by
        intro h; subst h; rw [Finset.pair_eq_singleton] at hxy
        have := congrArg Finset.card hxy; rw [Finset.card_singleton, Finset.card_pair huv] at this; omega
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hnotV : ∀ z : Fin n, z = a ∨ z = b ∨ z = x ∨ z = y → z ∉ Vcov (M.erase {u, v}) := by
        intro z hz hzin
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp hzin
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        rcases hz with hza | hzb | hzx | hzy
        · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hza ▸ hzf⟩)
        · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hzb ▸ hzf⟩)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) (hzx ▸ hzf)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (hzy ▸ hzf)
      let M1 := insert ({a, x} : Finset (Fin n)) (M.erase {u, v})
      have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
        matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV x (Or.inr (Or.inr (Or.inl rfl))))
      have hxb : x ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_self x {y}⟩)
      have hya : y ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
      have hb_not1 : b ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
          rcases hbf with rfl | rfl; exact hab rfl; exact hxb rfl
        · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
      have hy_not1 : y ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hyf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hyf
          rcases hyf with rfl | rfl; exact hya rfl; exact hxne rfl
        · exact hnotV y (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hyf⟩)
      let M2 := insert ({b, y} : Finset (Fin n)) M1
      have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hby (Finset.insert_subset hax ((Finset.erase_subset _ _).trans hMH))),
         matching_insert_pair hM1pd hb_not1 hy_not1⟩
      have h1not : ({a, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have h2not : ({b, y} : Finset (Fin n)) ∉ M1 := fun h =>
        hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hle := hMmax M2 hM2c
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem he] at hle
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      omega
    have hcard_pair_le : ∀ P : Fin n → Prop, [DecidablePred P] →
        (∀ w ∈ ({u, v} : Finset (Fin n)), ¬ P w) → (({u, v} : Finset (Fin n)).filter P).card = 0 :=
      fun P _ h => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h)
    have hcard_pair_le1 : ∀ P : Fin n → Prop, [DecidablePred P] → ∀ w₀ ∈ ({u, v} : Finset (Fin n)),
        ¬ P w₀ → (({u, v} : Finset (Fin n)).filter P).card ≤ 1 := by
      intro P _ w₀ hw₀ hnot
      have hsub : ({u, v} : Finset (Fin n)).filter P ⊆ ({u, v} : Finset (Fin n)).erase w₀ := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw₀, Finset.card_pair huv])
    have hcard_le2 : ∀ P : Fin n → Prop, [DecidablePred P] → (({u, v} : Finset (Fin n)).filter P).card ≤ 2 :=
      fun P _ => (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair huv])
    by_cases hua : u ∈ Na <;> by_cases hva : v ∈ Na
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Nb)).card = 0 := hcard_pair_le _ (fun w hw hwb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · exact hno_aug v u (Finset.pair_comm v u) hva (hwu ▸ hwb)
        · exact hno_aug u v rfl hua (hwv ▸ hwb))
      have := hcard_le2 (· ∈ Na); omega
    · have h1 := hcard_pair_le1 (· ∈ Na) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hva
      have h2 := hcard_pair_le1 (· ∈ Nb) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (fun hvb => hno_aug u v rfl hua hvb)
      omega
    · have h1 := hcard_pair_le1 (· ∈ Na) u (Finset.mem_insert_self u {v}) hua
      have h2 := hcard_pair_le1 (· ∈ Nb) u (Finset.mem_insert_self u {v}) (fun hub => hno_aug v u (Finset.pair_comm v u) hva hub)
      omega
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Na)).card = 0 := hcard_pair_le _ (fun w hw hwa => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv; exact hua (hwu ▸ hwa); exact hva (hwv ▸ hwa))
      have := hcard_le2 (· ∈ Nb); omega
  have hsum_Na : Na.card = M.sum (fun e => (e.filter (· ∈ Na)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Na)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Na)) = Na := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNa_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Na.card = (M.biUnion (fun e => e.filter (· ∈ Na))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Na)).card) := Finset.card_biUnion hdisj
  have hsum_Nb : Nb.card = M.sum (fun e => (e.filter (· ∈ Nb)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nb)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nb)) = Nb := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNb_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nb.card = (M.biUnion (fun e => e.filter (· ∈ Nb))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nb)).card) := Finset.card_biUnion hdisj
  have hsum_le : Na.card + Nb.card ≤ 2 * M.card := by
    rw [hsum_Na, hsum_Nb, ← Finset.sum_add_distrib]
    calc M.sum (fun e => (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card)
        ≤ M.sum (fun _ => 2) := Finset.sum_le_sum hedge
      _ = 2 * M.card := by simp [mul_comm]
  have hda : V.card ≤ 2 * Na.card := hdeg a haV
  have hdb : V.card ≤ 2 * Nb.card := hdeg b hbV
  omega

/-- Clean 5-line-idea lemma: if `S ⊆ V` and every `z ∈ S` has at least `|S|` neighbors in `H` inside `V`,
then `H` has a matching covering ALL of `S`! -/
private theorem exists_matching_covering_small_S {n : ℕ} (V S : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hSV : S ⊆ V) (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (hdeg : ∀ z ∈ S, S.card ≤ (V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ S ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hnot hall
  let Nz := V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)
  have hNz_sub : Nz ⊆ Vcov M := by
    intro w hw
    obtain ⟨_, hwz, hzw⟩ := Finset.mem_filter.mp hw
    by_contra hwM
    let M' := insert ({z, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzw hMH), matching_insert_pair hMpd hzM hwM⟩
    have hnot_in : ({z, w} : Finset (Fin n)) ∉ M := fun h => hzM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- For every e ∈ M, |e ∩ Nz| ≤ |e ∩ S|!
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Nz)).card ≤ (e.filter (· ∈ S)).card := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    have hswap : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Nz → y ∈ S := by
      intro x y hxy hxNz
      by_contra hyS
      have hzx : ({z, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNz).2.2
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hz_not : z ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
        exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
      have hx_not : x ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hxf⟩ := mem_Vcov_iff.mp h
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) hxf
      let M' := insert ({z, x} : Finset (Fin n)) (M.erase {u, v})
      have hM'c : M' ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzx ((Finset.erase_subset _ _).trans hMH)),
         matching_insert_pair hMe_pd hz_not hx_not⟩
      have hnot_in : ({z, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      have hc1 : M'.card = M.card := by
        rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem he]; omega
      have hsubS : insert z (Vcov M ∩ S) ⊆ Vcov M' ∩ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwz | hw'
        · rw [hwz]
          exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
        · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
          obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
          by_cases hfe : f = {u, v}
          · rw [hfe, ← hxy] at hwf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with hwx | hwy
            · rw [hwx]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩, hwx ▸ hwS⟩
            · exact (hyS (hwy ▸ hwS)).elim
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
      have hz_not_in : z ∉ Vcov M ∩ S := fun h => hzM (Finset.mem_inter.mp h).1
      have hsc := Finset.card_le_card hsubS
      rw [Finset.card_insert_of_notMem hz_not_in] at hsc
      have hle := hMmax M' hM'c
      dsimp only [score] at hle; rw [hc1] at hle; omega
    -- Map u ↦ v, v ↦ u on {u, v} injects {u, v} ∩ Nz into {u, v} ∩ S!
    refine Finset.card_le_card_of_injOn (fun w => if w = u then v else u) ?_ ?_
    · intro w hw
      obtain ⟨hwp, hwNz⟩ := Finset.mem_filter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with hwu | hwv
      · dsimp only; rw [hwu, if_pos rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hswap u v rfl (hwu ▸ hwNz)⟩
      · dsimp only; rw [hwv, if_neg huv.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hswap v u (Finset.pair_comm v u) (hwv ▸ hwNz)⟩
    · intro w₁ h₁ w₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).1
      have h₂' := (Finset.mem_filter.mp h₂).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
      dsimp only at heq
      rcases h₁' with h1u | h1v <;> rcases h₂' with h2u | h2v
      · exact h1u.trans h2u.symm
      · rw [h1u, h2v, if_pos rfl, if_neg huv.symm] at heq; exact (huv heq.symm).elim
      · rw [h1v, h2u, if_neg huv.symm, if_pos rfl] at heq; exact (huv heq).elim
      · exact h1v.trans h2v.symm
  have hsum_Nz : Nz.card = M.sum (fun e => (e.filter (· ∈ Nz)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nz)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nz)) = Nz := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNz_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nz.card = (M.biUnion (fun e => e.filter (· ∈ Nz))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nz)).card) := Finset.card_biUnion hdisj
  have hsum_S : (Vcov M ∩ S).card = M.sum (fun e => (e.filter (· ∈ S)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ S)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ S)) = Vcov M ∩ S := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter, mem_Vcov_iff]
      exact ⟨fun ⟨e, he, hwe, hwS⟩ => ⟨⟨e, he, hwe⟩, hwS⟩, fun ⟨⟨e, he, hwe⟩, hwS⟩ => ⟨e, he, hwe, hwS⟩⟩
    rw [← hbiu, Finset.card_biUnion hdisj]
  have hle1 : Nz.card ≤ (Vcov M ∩ S).card := by
    rw [hsum_Nz, hsum_S]; exact Finset.sum_le_sum hedge
  have hle2 : (Vcov M ∩ S).card ≤ S.card - 1 := by
    have hsub : Vcov M ∩ S ⊆ S.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => hzM (heq ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hzS])
  have hd : S.card ≤ Nz.card := hdeg z hzS
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
  omega

/-- Helper: list cardinality bound `n - 1 ≤ |lists e| + |R e.1| + |R e.2|`. -/
private lemma lists_card_ge {n : ℕ} (R : Fin n → Finset (Finset (Fin n))) (d : Finset (Fin n) → Fin (n - 1))
    (e : Fin n × Fin n) :
    n - 1 ≤ ((Finset.univ : Finset (Fin (n - 1))) \ ((R e.1).image d ∪ (R e.2).image d)).card +
      (R e.1).card + (R e.2).card := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hu : ((R e.1).image d ∪ (R e.2).image d).card ≤ (R e.1).card + (R e.2).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  omega


/-- If `y ∈ U` has `|T(y)| = |U| - 1`, then its degree in `H₂` is `|U| - 1 - hitB(y)`. -/
private lemma deg_H2_of_T_eq_u_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hyU : y ∈ U_of B) (hT : (T_of (LU_of L B) y).card = (U_of B).card - 1) :
    ((U_of B).filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2_of L B)).card =
      (U_of B).card - 1 - hitB_of (LU_of L B) B y := by
  set U := U_of B
  set F := LU_of L B
  let A := (T_of F y).filter (fun a => (a ∩ B).Nonempty)
  let C := (T_of F y).filter (fun a => ¬ (a ∩ B).Nonempty)
  have hpart : A.card + C.card = (T_of F y).card :=
    Finset.card_filter_add_card_filter_not (s := T_of F y) (fun a => (a ∩ B).Nonempty)
  have hA_eq : A.card = hitB_of F B y := by
    congr 1; ext a; simp only [A, T_of, Finset.mem_filter, and_assoc]
  have hbij : (U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2_of L B)).card = C.card := by
    refine Finset.card_bij (fun w _ => ({y, w} : Finset (Fin n))) ?_ ?_ ?_
    · intro w hw
      obtain ⟨_, hwy, hH2⟩ := Finset.mem_filter.mp hw
      have hdisj := pair_mem_H2_disjoint hH2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH2).1, Finset.mem_insert_self _ _⟩, ?_⟩
      rintro ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    · intro w₁ h₁ w₂ h₂ heq
      have h1ne := (Finset.mem_filter.mp h₁).2.1
      have hw₁in : w₁ ∈ ({y, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁in
      exact hw₁in.resolve_left h1ne
    · intro a ha
      obtain ⟨haT, ha_nB⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, hya⟩ := Finset.mem_filter.mp haT
      have ha2U : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hT a haT
      have ha_disjB : Disjoint a B := Finset.disjoint_left.mpr fun x hxa hxB =>
        ha_nB ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
      have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
      have h0 : (a ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ha_disjB)
      have ha2 : a.card = 2 := by omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (a.erase y).card = 1 by rw [Finset.card_erase_of_mem hya, ha2])
      have hwm := Finset.mem_erase.mp (hw.symm ▸ Finset.mem_singleton_self w)
      have haeq : a = {y, w} := by
        have hsub : ({y, w} : Finset (Fin n)) ⊆ a := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hya; exact hwm.2
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwm.1.symm, ha2])).symm
      have hwU : w ∈ U := mem_U_iff.mpr (Finset.disjoint_left.mp ha_disjB hwm.2)
      exact ⟨w, Finset.mem_filter.mpr ⟨hwU, hwm.1, Finset.mem_filter.mpr ⟨haeq ▸ haF, Finset.card_pair hwm.1.symm⟩⟩, haeq.symm⟩
  omega


end E19PairwiseBCollision


/- Full unconditional proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H1` (all `n ≥ 20`)
via the 1-shared-color star extension + 3-tier Galvin kernel orientation! -/

open Finset
open scoped Classical

namespace E19H1FullProof

open E19PairwiseBCollision

/-- Greedy coloring of a star `{y₀, w}` (`w ∈ ws`) avoiding `c_fresh` and all `F₀`-blocks at `w`. -/
private lemma greedy_color_star {n : ℕ} (_hn : 2 ≤ n)
    (F₀ : Finset (Finset (Fin n))) (d₁ : Finset (Fin n) → Fin (n - 1))
    (c_fresh : Fin (n - 1)) (w_star : Fin n)
    (ws : List (Fin n)) (hnd : ws.Nodup) (hw_not : w_star ∉ ws)
    (hdeg : ∀ w ∈ ws, (F₀.filter (fun a => w ∈ a)).card + ws.length + 1 ≤ n - 1) :
    ∃ dS : Fin n → Fin (n - 1),
      dS w_star = c_fresh ∧
      (∀ w ∈ ws, dS w ≠ c_fresh) ∧
      (∀ w₁ ∈ ws, ∀ w₂ ∈ ws, w₁ ≠ w₂ → dS w₁ ≠ dS w₂) ∧
      (∀ w ∈ ws, ∀ a ∈ F₀, w ∈ a → dS w ≠ d₁ a) := by
  induction ws with
  | nil =>
    exact ⟨fun _ => c_fresh, rfl, by simp, by simp, by simp⟩
  | cons w rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hw_not_r : w ∉ rest := (List.nodup_cons.mp hnd).1
    have hws_not_r : w_star ∉ rest := fun h => hw_not (List.mem_cons_of_mem w h)
    have hws_ne_w : w_star ≠ w := fun h => hw_not (h ▸ List.mem_cons_self)
    have hdeg_r : ∀ v ∈ rest, (F₀.filter (fun a => v ∈ a)).card + rest.length + 1 ≤ n - 1 := by
      intro v hv
      have h := hdeg v (List.mem_cons_of_mem w hv)
      rw [List.length_cons] at h; omega
    obtain ⟨dS, hdS_star, hdS_ne, hdS_inj, hdS_F0⟩ := ih hnd_r hws_not_r hdeg_r
    let forb : Finset (Fin (n - 1)) :=
      (F₀.filter (fun a => w ∈ a)).image d₁ ∪ insert c_fresh (rest.toFinset.image dS)
    have hforb_lt : forb.card < (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : ((F₀.filter (fun a => w ∈ a)).image d₁).card ≤ (F₀.filter (fun a => w ∈ a)).card :=
        Finset.card_image_le
      have h2 : (insert c_fresh (rest.toFinset.image dS)).card ≤ 1 + rest.length := by
        have ha := Finset.card_insert_le c_fresh (rest.toFinset.image dS)
        have hb : (rest.toFinset.image dS).card ≤ rest.toFinset.card := Finset.card_image_le
        have hc := List.toFinset_card_le rest
        omega
      have hu := Finset.card_union_le ((F₀.filter (fun a => w ∈ a)).image d₁) (insert c_fresh (rest.toFinset.image dS))
      have hdw := hdeg w List.mem_cons_self
      rw [List.length_cons] at hdw
      change ((F₀.filter (fun a => w ∈ a)).image d₁ ∪ insert c_fresh (rest.toFinset.image dS)).card < n - 1
      omega
    obtain ⟨col, hcol_mem⟩ := Finset.card_pos.mp (by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forb)
      omega : 0 < ((Finset.univ : Finset (Fin (n - 1))) \ forb).card)
    have hcol_not : col ∉ forb := (Finset.mem_sdiff.mp hcol_mem).2
    let dS' (v : Fin n) : Fin (n - 1) := if v = w then col else dS v
    refine ⟨dS', ?_, ?_, ?_, ?_⟩
    · dsimp only [dS']; rw [if_neg hws_ne_w]; exact hdS_star
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hvr
      · dsimp only [dS']; rw [if_pos rfl]
        exact fun h => hcol_not (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))
      · have hvw : v ≠ w := fun h => hw_not_r (h ▸ hvr)
        dsimp only [dS']; rw [if_neg hvw]; exact hdS_ne v hvr
    · intro v₁ hv₁ v₂ hv₂ hne
      rcases List.mem_cons.mp hv₁ with hv1w | hv1r <;> rcases List.mem_cons.mp hv₂ with hv2w | hv2r
      · exact (hne (hv1w.trans hv2w.symm)).elim
      · have h2ne : v₂ ≠ w := fun h => hw_not_r (h ▸ hv2r)
        dsimp only [dS']; rw [if_pos hv1w, if_neg h2ne]
        exact fun h => hcol_not (Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨v₂, List.mem_toFinset.mpr hv2r, h.symm⟩)))
      · have h1ne : v₁ ≠ w := fun h => hw_not_r (h ▸ hv1r)
        dsimp only [dS']; rw [if_neg h1ne, if_pos hv2w]
        exact fun h => hcol_not (Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨v₁, List.mem_toFinset.mpr hv1r, h⟩)))
      · have h1ne : v₁ ≠ w := fun h => hw_not_r (h ▸ hv1r)
        have h2ne : v₂ ≠ w := fun h => hw_not_r (h ▸ hv2r)
        dsimp only [dS']; rw [if_neg h1ne, if_neg h2ne]; exact hdS_inj v₁ hv1r v₂ hv2r hne
    · intro v hv a ha hva
      rcases List.mem_cons.mp hv with rfl | hvr
      · dsimp only [dS']; rw [if_pos rfl]
        exact fun h => hcol_not (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hva⟩, h.symm⟩))
      · have hvw : v ≠ w := fun h => hw_not_r (h ▸ hvr)
        dsimp only [dS']; rw [if_neg hvw]; exact hdS_F0 v hvr a ha hva

/-- Injective relabeling of `Fin m` pushing a subset `S` into `{0, ..., S.card - 1}`. -/
private lemma exists_push_low_inj {m : ℕ} (S : Finset (Fin m)) :
    ∃ π : Fin m → Fin m, Function.Injective π ∧ ∀ k ∈ S, (π k).val < S.card := by
  have hSc : S.card + (Finset.univ \ S).card = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h; omega
  let eS : {k : Fin m // k ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let eSc : {k : Fin m // k ∈ Finset.univ \ S} ≃ Fin (m - S.card) :=
    Fintype.equivFinOfCardEq (by simp)
  let π (k : Fin m) : Fin m :=
    if h : k ∈ S then ⟨(eS ⟨k, h⟩).val, by have := (eS ⟨k, h⟩).isLt; omega⟩
    else ⟨S.card + (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).val,
      by have := (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).isLt; omega⟩
  refine ⟨π, ?_, ?_⟩
  · intro k₁ k₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [π] at hv
    by_cases h1 : k₁ ∈ S <;> by_cases h2 : k₂ ∈ S
    · simp only [dif_pos h1, dif_pos h2] at hv
      exact congrArg Subtype.val (eS.injective (Fin.ext hv))
    · simp only [dif_pos h1, dif_neg h2] at hv
      have := (eS ⟨k₁, h1⟩).isLt; omega
    · simp only [dif_neg h1, dif_pos h2] at hv
      have := (eS ⟨k₂, h2⟩).isLt; omega
    · simp only [dif_neg h1, dif_neg h2] at hv
      have hsc : (eSc ⟨k₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₁, h1⟩⟩) =
          (eSc ⟨k₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₂, h2⟩⟩) := Fin.ext (by omega)
      exact congrArg Subtype.val (eSc.injective hsc)
  · intro k hk
    dsimp only [π]; rw [dif_pos hk]; exact (eS ⟨k, hk⟩).isLt


end E19H1FullProof

open E19PairwiseBCollision E19H1FullProof in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.H1 := by
  intro n L hn20 hsize hlin hcov _ _ _
  rintro ⟨B, hB, h2B, hu10, hreg2, _hbu, hspan, _hLUcard, hD0_1, hC0_1, _⟩
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hu10' : 10 ≤ U.card := hu10
  have hub : U.card ≤ B.card := by omega
  have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
  have hdb : ∀ x ∈ B, (T_of F x).card ≤ 2 := fun x hx => by have := hreg2 x hx; change (T_of F x).card = 2 at this; omega
  have hcolG : ∀ y ∈ U, (col G y).card + hitB_of F B y = B.card := fun y hy => col_crossG_card hB hsize hlin hcov hy
  have hrowG : ∀ x ∈ B, (row G x).card + 2 * (T_of F x).card ≤ U.card := fun x hx => row_crossG_le_sub_two_mul hB hlin hcov hx
  -- Unique isolated vertex y₀ ∈ D₀ = C₀!
  have hD0_eq1 : (D0_of F B).card = 1 := hD0_1
  obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hD0_eq1
  have hy₀_D0 : y₀ ∈ D0_of F B := hy₀_eq ▸ Finset.mem_singleton_self y₀
  have hy₀U : y₀ ∈ U := (Finset.mem_filter.mp hy₀_D0).1
  have hy₀_hit0 : hitB_of F B y₀ = 0 := (Finset.mem_filter.mp hy₀_D0).2
  have hy₀_T : (T_of F y₀).card = U.card - 1 := by
    have hC0_1' : ((D0_of F B).filter (fun y => (T_of F y).card = U.card - 1)).card = 1 := hC0_1
    have hCpos : ((D0_of F B).filter (fun y => (T_of F y).card = U.card - 1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hCpos
    obtain ⟨hyD, hyT⟩ := Finset.mem_filter.mp hy
    have heq : y = y₀ := Finset.mem_singleton.mp (hy₀_eq ▸ hyD)
    exact heq ▸ hyT
  have hU_sdiff_D0 : U \ D0_of F B = U.erase y₀ := by
    rw [hy₀_eq]; ext y; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  have hUer_card : (U.erase y₀).card = U.card - 1 := Finset.card_erase_of_mem hy₀U
  -- Every block of F containing y₀ is a 2-block {y₀, w} in H₂!
  have hy₀_pair : ∀ w ∈ U.erase y₀, ({y₀, w} : Finset (Fin n)) ∈ H2_of L B := by
    intro w hw
    obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y₀ w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hy₀U hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hy₀U).mp hy₀_T c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y₀ := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
    have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
    have hceq : c = {y₀, w} := by
      have hsub : ({y₀, w} : Finset (Fin n)) ⊆ c := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hF_y0_pair : ∀ a ∈ F, y₀ ∈ a → ∃ w ∈ U.erase y₀, a = {y₀, w} := by
    intro a haF hya
    have ha2U : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hy₀U).mp hy₀_T a (Finset.mem_filter.mpr ⟨haF, hya⟩)
    have ha_disjB : Disjoint a B := Finset.disjoint_left.mpr fun x hxa hxB => by
      have hpos : 0 < hitB_of F B y₀ := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
      omega
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have h0 : (a ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ha_disjB)
    have ha2 : a.card = 2 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (a.erase y₀).card = 1 by rw [Finset.card_erase_of_mem hya, ha2])
    have hwm := Finset.mem_erase.mp (hw.symm ▸ Finset.mem_singleton_self w)
    have hwU : w ∈ U := mem_U_iff.mpr (Finset.disjoint_left.mp ha_disjB hwm.2)
    have haeq : a = {y₀, w} := by
      have hsub : ({y₀, w} : Finset (Fin n)) ⊆ a := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hya; exact hwm.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwm.1.symm, ha2])).symm
    exact ⟨w, Finset.mem_erase.mpr ⟨hwm.1, hwU⟩, haeq⟩
  -- Step 1: Bound |W₁| ≤ U.card - 4, hence |T₁| = |W₁ ∪ {y₀}| ≤ U.card - 3!
  let W₁ := (U.erase y₀).filter (fun y => hitB_of F B y = 1)
  let T₁ := insert y₀ W₁
  have hT₁_sub : T₁ ⊆ U := Finset.insert_subset hy₀U ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
  have hFhit_card : (Fhit_of F B).card = 2 * B.card := by
    have h1 : (Fhit_of F B).card = B.sum (fun x => (T_of F x).card) := card_Fhit_eq_sum_B hB hlin
    calc (Fhit_of F B).card = B.sum (fun x => (T_of F x).card) := h1
      _ = B.sum (fun _ => 2) := Finset.sum_congr rfl fun x hx => hreg2 x hx
      _ = 2 * B.card := by simp [mul_comm]
  have hW₁_le : W₁.card ≤ U.card - 4 := by
    have h2F : 2 * (Fhit_of F B).card ≤ (U \ D0_of F B).sum (hitB_of F B) := two_mul_Fhit_le_sum_hitB (L := L) (B := B)
    rw [hU_sdiff_D0, hFhit_card] at h2F
    have hW1_sub : W₁ ⊆ U.erase y₀ := Finset.filter_subset _ _
    have hsum_split : (U.erase y₀).sum (hitB_of F B) =
        ((U.erase y₀) \ W₁).sum (hitB_of F B) + W₁.sum (hitB_of F B) := (Finset.sum_sdiff hW1_sub).symm
    have hsum_W1 : W₁.sum (hitB_of F B) = W₁.card := by
      calc W₁.sum (hitB_of F B) = W₁.sum (fun _ => 1) := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
        _ = W₁.card := by simp
    have hsum_rest : ((U.erase y₀) \ W₁).sum (hitB_of F B) ≤ ((U.erase y₀) \ W₁).card * (U.card - 2) := by
      calc ((U.erase y₀) \ W₁).sum (hitB_of F B)
          ≤ ((U.erase y₀) \ W₁).sum (fun _ => U.card - 2) := Finset.sum_le_sum fun y hy => by
            have hy1 : y ∈ U \ D0_of F B := hU_sdiff_D0.symm ▸ (Finset.mem_sdiff.mp hy).1
            have hle : hitB_of F B y ≤ (U \ D0_of F B).card - 1 := hitB_le_U_sdiff_D0_sub_one hlin hcov hy1
            rw [hU_sdiff_D0, hUer_card] at hle; exact hle
        _ = ((U.erase y₀) \ W₁).card * (U.card - 2) := by simp
    have hrest_c : ((U.erase y₀) \ W₁).card + W₁.card = U.card - 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hW1_sub; omega
    by_contra hgt
    have hrc : ((U.erase y₀) \ W₁).card ≤ 2 := by omega
    have hmul : ((U.erase y₀) \ W₁).card * (U.card - 2) ≤ 2 * (U.card - 2) := Nat.mul_le_mul_right _ hrc
    omega
  have hT₁_le : T₁.card ≤ U.card - 3 := by
    have hnot : y₀ ∉ W₁ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    rw [Finset.card_insert_of_notMem hnot]; omega
  -- Step 2: Matching M ⊆ H₂ covering S₁ = {y ∈ T₁ : |T(y)| = U.card - 1}!
  let S₁ := T₁.filter (fun y => (T_of F y).card = U.card - 1)
  have hS₁_sub_U : S₁ ⊆ U := (Finset.filter_subset _ _).trans hT₁_sub
  have hH2_sub : ∀ e ∈ H2_of L B, e.card = 2 ∧ e ⊆ U := fun e he =>
    ⟨(Finset.mem_filter.mp he).2, fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp (pair_mem_H2_disjoint he) hw)⟩
  obtain ⟨M, hMH, hMpd, hMcov⟩ := exists_matching_covering_small_S U S₁ (H2_of L B) hS₁_sub_U hH2_sub (fun y hy => by
    obtain ⟨hyT₁, hyT⟩ := Finset.mem_filter.mp hy
    have hhit : hitB_of F B y ≤ 1 := by
      rcases Finset.mem_insert.mp hyT₁ with rfl | hyW
      · omega
      · have := (Finset.mem_filter.mp hyW).2; omega
    have hdeg := deg_H2_of_T_eq_u_sub_one hlin hcov (hT₁_sub hyT₁) hyT
    change (U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2_of L B)).card = U.card - 1 - hitB_of F B y at hdeg
    have hS1_le : S₁.card ≤ T₁.card := Finset.card_filter_le _ _
    omega)
  have hMF : M ⊆ F := hMH.trans (Finset.filter_subset _ _)
  have hMd : ∀ a ∈ M, Disjoint a B := fun a ha => pair_mem_H2_disjoint (hMH ha)
  -- Step 3: Pick x* ∈ B, a₀ ∈ T(x*), and w* ∈ (U.erase y₀) \ a₀ with {y₀, w*} ∉ M!
  obtain ⟨x_star, hx_star⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨a₀, ha₀T⟩ := Finset.card_pos.mp (by have := hreg2 x_star hx_star; change (T_of F x_star).card = 2 at this; omega : 0 < (T_of F x_star).card)
  have ha₀F : a₀ ∈ F := (Finset.mem_filter.mp ha₀T).1
  have hx_a₀ : x_star ∈ a₀ := (Finset.mem_filter.mp ha₀T).2
  have hy₀_not_a₀ : y₀ ∉ a₀ := fun h => by
    have hpos : 0 < hitB_of F B y₀ := Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀F, h, ⟨x_star, Finset.mem_inter.mpr ⟨hx_a₀, hx_star⟩⟩⟩⟩
    omega
  have ha₀_not_M : a₀ ∉ M := fun h => Finset.disjoint_left.mp (hMd a₀ h) hx_a₀ hx_star
  -- There are at least 2 vertices in (U.erase y₀) \ a₀, and at most 1 of them is matched to y₀ in M!
  have hcand_ge2 : 2 ≤ ((U.erase y₀) \ (a₀ ∩ U)).card := by
    have hsub : a₀ ∩ U ⊆ U.erase y₀ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hy₀_not_a₀ (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    have h := Finset.card_sdiff_add_card_eq_card hsub
    have hsp : (a₀ ∩ U).card + 3 ≤ U.card := hspan a₀ ha₀F
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((U.erase y₀) \ (a₀ ∩ U)).card)
  have hw_star_ex : ∃ w_star ∈ (U.erase y₀) \ (a₀ ∩ U), ({y₀, w_star} : Finset (Fin n)) ∉ M := by
    by_cases h1 : ({y₀, w₁} : Finset (Fin n)) ∉ M
    · exact ⟨w₁, hw₁, h1⟩
    · push Not at h1
      refine ⟨w₂, hw₂, fun h2 => ?_⟩
      have hne : ({y₀, w₁} : Finset (Fin n)) ≠ {y₀, w₂} := fun heq => by
        have hin : w₁ ∈ ({y₀, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin
        exact hin.elim (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw₁).1).1 hw12
      exact Finset.disjoint_left.mp (hMpd h1 h2 hne) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  obtain ⟨w_star, hw_star_mem, hw_star_notM⟩ := hw_star_ex
  have hw_star_er : w_star ∈ U.erase y₀ := (Finset.mem_sdiff.mp hw_star_mem).1
  have hw_star_not_a₀ : w_star ∉ a₀ := fun h =>
    (Finset.mem_sdiff.mp hw_star_mem).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_erase.mp hw_star_er).2⟩)
  -- Step 4: Color F₀ = F.filter (y₀ ∉ ·) with Chang-Lawler (q₀ = 3*(u-1)/2), recolor a₀ & {y₀, w*} to c_fresh = q₀,
  -- and greedily color all remaining star edges {y₀, w}!
  let F₀ := F.filter (fun a => y₀ ∉ a)
  let q₀ := 3 * (U.card - 1) / 2
  have hq₀_lt : q₀ < n - 1 := by dsimp only [q₀]; omega
  have hd₀_ex : ∃ d₀ : Finset (Fin n) → Fin q₀,
      ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₀ a ≠ d₀ c := by
    let V₀ : Finset (Fin n) := Finset.univ.erase y₀
    let n₀ := V₀.card
    let eV : {v : Fin n // v ∈ V₀} ≃ Fin n₀ := Fintype.equivFinOfCardEq (by simp [n₀])
    let proj (a : Finset (Fin n)) : Finset (Fin n₀) := Finset.univ.filter (fun i => (eV.symm i).1 ∈ a)
    have hproj_mem : ∀ a i, i ∈ proj a ↔ (eV.symm i).1 ∈ a := fun a i => by simp [proj]
    have hproj_inter : ∀ a c, proj (a ∩ c) = proj a ∩ proj c := fun a c => by ext i; simp [hproj_mem]
    have hproj_card : ∀ a : Finset (Fin n), y₀ ∉ a → (proj a).card = a.card := by
      intro a ha
      refine Finset.card_bij (fun i _ => (eV.symm i).1)
        (fun i hi => (hproj_mem a i).mp hi)
        (fun _ _ _ _ heq => eV.symm.injective (Subtype.ext heq))
        (fun x hx => ?_)
      have hxV : x ∈ V₀ := Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), Finset.mem_univ x⟩
      exact ⟨eV ⟨x, hxV⟩, (hproj_mem a _).mpr (by simpa using hx), by simp⟩
    have hproj_inj : ∀ a c : Finset (Fin n), y₀ ∉ a → y₀ ∉ c → proj a = proj c → a = c := by
      intro a c ha hc heq
      ext x; constructor
      · intro hxa
        have hxV : x ∈ V₀ := Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hxa), Finset.mem_univ x⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj a := (hproj_mem a _).mpr (by simpa using hxa)
        rw [heq] at h1; simpa using (hproj_mem c _).mp h1
      · intro hxc
        have hxV : x ∈ V₀ := Finset.mem_erase.mpr ⟨fun h => hc (h ▸ hxc), Finset.mem_univ x⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj c := (hproj_mem c _).mpr (by simpa using hxc)
        rw [← heq] at h1; simpa using (hproj_mem a _).mp h1
    have hy₀_notB : y₀ ∉ B := mem_U_iff.mp hy₀U
    let L₀ := (L.filter (fun a => y₀ ∉ a)).image proj
    let B' := proj B
    have hB'L₀ : B' ∈ L₀ := Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hy₀_notB⟩, rfl⟩
    have hU'_eq : Finset.univ \ B' = proj (U.erase y₀) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hproj_mem, B', Finset.mem_erase, U, mem_U_iff]
      have hiV := (eV.symm i).2
      have hiy : (eV.symm i).1 ≠ y₀ := (Finset.mem_erase.mp hiV).1
      tauto
    have hU'_card : (Finset.univ \ B').card = U.card - 1 := by
      rw [hU'_eq, hproj_card (U.erase y₀) (Finset.notMem_erase y₀ U), hUer_card]
    have hlin₀ : ∀ a' ∈ L₀, ∀ c' ∈ L₀, a' ≠ c' → (a' ∩ c').card ≤ 1 := by
      intro a' ha' c' hc' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨haL, hay⟩ := Finset.mem_filter.mp ha
      obtain ⟨hcL, hcy⟩ := Finset.mem_filter.mp hc
      have hac : a ≠ c := fun h => hne (congrArg proj h)
      rw [← hproj_inter, hproj_card (a ∩ c) (fun h => hay (Finset.mem_inter.mp h).1)]
      exact hlin a haL c hcL hac
    have hLU₀_eq : ∀ a ∈ F₀, proj a ∈ (L₀.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card) := by
      intro a ha
      obtain ⟨haF, hay⟩ := Finset.mem_filter.mp ha
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have haB := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have hne' : proj a ≠ B' := fun h => haB (hproj_inj a B hay hy₀_notB h)
      have haU_eq : a ∩ U.erase y₀ = a ∩ U := by
        ext w; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hay (h ▸ h1), h2⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne', Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, hay⟩, rfl⟩⟩, ?_⟩
      rw [hU'_eq, ← hproj_inter, hproj_card (a ∩ U.erase y₀) (fun h => hay (Finset.mem_inter.mp h).1), haU_eq]
      exact (Finset.mem_filter.mp haF).2
    have hdb₀ : ∀ i ∈ B', (((L₀.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter
        (fun e => i ∈ e)).card ≤ 1 + 1 := by
      intro i hiB'
      have hxB : (eV.symm i).1 ∈ B := (hproj_mem B i).mp hiB'
      have hsub : ((L₀.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter (fun e => i ∈ e) ⊆
          (T_of F (eV.symm i).1).image proj := by
        intro a' ha'
        obtain ⟨ha'LU, hia'⟩ := Finset.mem_filter.mp ha'
        obtain ⟨ha'er, ha'2⟩ := Finset.mem_filter.mp ha'LU
        obtain ⟨hne', ha'L₀⟩ := Finset.mem_erase.mp ha'er
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'L₀
        obtain ⟨haL, hay⟩ := Finset.mem_filter.mp ha
        have haB : a ≠ B := fun h => hne' (congrArg proj h)
        have h2U : 2 ≤ (a ∩ U).card := by
          rw [hU'_eq, ← hproj_inter, hproj_card (a ∩ U.erase y₀) (fun h => hay (Finset.mem_inter.mp h).1)] at ha'2
          exact ha'2.trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset _ _)))
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩,
          (hproj_mem a i).mp hia'⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hdb _ hxB))
    obtain ⟨c₀_col, hc₀_col⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := q₀) L₀ B' hB'L₀ hlin₀ hdb₀
      (by rw [hU'_card]; omega)
      (by rw [hU'_card]; dsimp only [q₀]; omega)
      (by rw [hU'_card]; dsimp only [q₀]; omega)
    let zq : Fin q₀ := ⟨0, by dsimp only [q₀]; omega⟩
    refine ⟨fun a => if h : a ∈ F₀ then c₀_col ⟨proj a, hLU₀_eq a h⟩ else zq, ?_⟩
    intro a ha c hc hne hmeet heq
    simp only [dif_pos ha, dif_pos hc] at heq
    have hay := (Finset.mem_filter.mp ha).2
    have hcy := (Finset.mem_filter.mp hc).2
    have hne' : proj a ≠ proj c := fun h => hne (hproj_inj a c hay hcy h)
    have hmeet' : (proj a ∩ proj c).Nonempty := by
      obtain ⟨w, hw⟩ := hmeet
      obtain ⟨hwa, hwc⟩ := Finset.mem_inter.mp hw
      have hwV : w ∈ V₀ := Finset.mem_erase.mpr ⟨fun h => hay (h ▸ hwa), Finset.mem_univ w⟩
      exact ⟨eV ⟨w, hwV⟩, Finset.mem_inter.mpr ⟨(hproj_mem a _).mpr (by simpa using hwa), (hproj_mem c _).mpr (by simpa using hwc)⟩⟩
    exact hc₀_col ⟨proj a, hLU₀_eq a ha⟩ ⟨proj c, hLU₀_eq c hc⟩ (fun h => hne' (congrArg Subtype.val h)) hmeet' heq
  obtain ⟨d₀, hd₀⟩ := hd₀_ex
  let c_fresh : Fin (n - 1) := ⟨q₀, hq₀_lt⟩
  let d₁ (a : Finset (Fin n)) : Fin (n - 1) :=
    if a = a₀ then c_fresh else ⟨(d₀ a).val, (d₀ a).isLt.trans hq₀_lt⟩
  have hd₁_proper : ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₁ a ≠ d₁ c := by
    intro a ha c hc hne hmeet
    dsimp only [d₁]
    by_cases h1 : a = a₀ <;> by_cases h2 : c = a₀
    · exact (hne (h1.trans h2.symm)).elim
    · rw [if_pos h1, if_neg h2]; intro h; have hv := congrArg Fin.val h; dsimp only [c_fresh] at hv; have := (d₀ c).isLt; omega
    · rw [if_neg h1, if_pos h2]; intro h; have hv := congrArg Fin.val h; dsimp only [c_fresh] at hv; have := (d₀ a).isLt; omega
    · rw [if_neg h1, if_neg h2]; intro h; exact hd₀ a ha c hc hne hmeet (Fin.ext (congrArg (fun t : Fin (n - 1) => t.val) h))
  let ws : List (Fin n) := ((U.erase y₀).erase w_star).toList
  have hws_nd : ws.Nodup := Finset.nodup_toList _
  have hws_not : w_star ∉ ws := by simp [ws]
  have hws_len : ws.length = U.card - 2 := by
    dsimp only [ws]; rw [Finset.length_toList, Finset.card_erase_of_mem hw_star_er, hUer_card]; omega
  have hws_deg : ∀ w ∈ ws, (F₀.filter (fun a => w ∈ a)).card + ws.length + 1 ≤ n - 1 := by
    intro w hw
    have hwer : w ∈ U.erase y₀ := (Finset.mem_erase.mp (Finset.mem_toList.mp hw)).2
    have hwU : w ∈ U := (Finset.mem_erase.mp hwer).2
    have hpT : ({y₀, w} : Finset (Fin n)) ∈ T_of F w :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hy₀_pair w hwer)).1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hsub : F₀.filter (fun a => w ∈ a) ⊆ (T_of F w).erase ({y₀, w} : Finset (Fin n)) := fun a ha => by
      obtain ⟨haF0, hwa⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, hay⟩ := Finset.mem_filter.mp haF0
      exact Finset.mem_erase.mpr ⟨fun h => hay (h ▸ Finset.mem_insert_self _ _), Finset.mem_filter.mpr ⟨haF, hwa⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hpT] at hc
    have hTle : (T_of F w).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hwU
    omega
  obtain ⟨dS, hdS_star, hdS_ne, hdS_inj, hdS_F0⟩ := greedy_color_star (by omega) F₀ d₁ c_fresh w_star ws hws_nd hws_not hws_deg
  -- Combine d₁ (on F₀) and dS (on S_{y₀}) into d : F → Fin (n - 1)!
  let d (a : Finset (Fin n)) : Fin (n - 1) :=
    if y₀ ∉ a then d₁ a
    else if h : ∃ w ∈ U.erase y₀, a = {y₀, w} then dS h.choose
    else c_fresh
  have hd_F0 : ∀ a ∈ F₀, d a = d₁ a := fun a ha => by dsimp only [d]; rw [if_pos (Finset.mem_filter.mp ha).2]
  have hd_star : ∀ w ∈ U.erase y₀, d ({y₀, w} : Finset (Fin n)) = dS w := by
    intro w hw
    have hyin : ¬ (y₀ ∉ ({y₀, w} : Finset (Fin n))) := not_not.mpr (Finset.mem_insert_self _ _)
    have hex : ∃ w' ∈ U.erase y₀, ({y₀, w} : Finset (Fin n)) = {y₀, w'} := ⟨w, hw, rfl⟩
    dsimp only [d]; rw [if_neg hyin, dif_pos hex]
    set w' := hex.choose
    have heq : ({y₀, w} : Finset (Fin n)) = {y₀, w'} := hex.choose_spec.2
    have hwin : w' ∈ ({y₀, w} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwin
    have hweq : w' = w := hwin.resolve_left (Finset.mem_erase.mp hex.choose_spec.1).1
    rw [hweq]
  have hd_proper : ∀ a ∈ F, ∀ c ∈ F, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
    intro a ha c hc hne hmeet
    by_cases h1 : y₀ ∉ a <;> by_cases h2 : y₀ ∉ c
    · have ha0 : a ∈ F₀ := Finset.mem_filter.mpr ⟨ha, h1⟩
      have hc0 : c ∈ F₀ := Finset.mem_filter.mpr ⟨hc, h2⟩
      rw [hd_F0 a ha0, hd_F0 c hc0]; exact hd₁_proper a ha0 c hc0 hne hmeet
    · push Not at h2
      have ha0 : a ∈ F₀ := Finset.mem_filter.mpr ⟨ha, h1⟩
      obtain ⟨w, hw, rfl⟩ := hF_y0_pair c hc h2
      rw [hd_F0 a ha0, hd_star w hw]
      obtain ⟨z, hz⟩ := hmeet
      obtain ⟨hza, hzc⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzc
      have hwa : w ∈ a := by rcases hzc with rfl | rfl; exact (h1 hza).elim; exact hza
      by_cases hws' : w = w_star
      · rw [hws', hdS_star]
        have hne_a0 : a ≠ a₀ := fun h => hw_star_not_a₀ (h ▸ hws' ▸ hwa)
        dsimp only [d₁]; rw [if_neg hne_a0]
        intro h; have hv := congrArg Fin.val h; dsimp only [c_fresh] at hv; have := (d₀ a).isLt; omega
      · exact (hdS_F0 w (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hws', hw⟩)) a ha0 hwa).symm
    · push Not at h1
      have hc0 : c ∈ F₀ := Finset.mem_filter.mpr ⟨hc, h2⟩
      obtain ⟨w, hw, rfl⟩ := hF_y0_pair a ha h1
      rw [hd_star w hw, hd_F0 c hc0]
      obtain ⟨z, hz⟩ := hmeet
      obtain ⟨hza, hzc⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hza
      have hwc : w ∈ c := by rcases hza with rfl | rfl; exact (h2 hzc).elim; exact hzc
      by_cases hws' : w = w_star
      · rw [hws', hdS_star]
        have hne_a0 : c ≠ a₀ := fun h => hw_star_not_a₀ (h ▸ hws' ▸ hwc)
        dsimp only [d₁]; rw [if_neg hne_a0]
        intro h; have hv := congrArg Fin.val h; dsimp only [c_fresh] at hv; have := (d₀ c).isLt; omega
      · exact hdS_F0 w (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hws', hw⟩)) c hc0 hwc
    · push Not at h1 h2
      obtain ⟨w₁, hw₁, rfl⟩ := hF_y0_pair a ha h1
      obtain ⟨w₂, hw₂, rfl⟩ := hF_y0_pair c hc h2
      have hw12 : w₁ ≠ w₂ := fun h => hne (by rw [h])
      rw [hd_star w₁ hw₁, hd_star w₂ hw₂]
      by_cases h1s : w₁ = w_star
      · rw [h1s, hdS_star]; exact (hdS_ne w₂ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨fun h => hw12 (h1s.trans h.symm), hw₂⟩))).symm
      · by_cases h2s : w₂ = w_star
        · rw [h2s, hdS_star]; exact hdS_ne w₁ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h1s, hw₁⟩))
        · exact hdS_inj w₁ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h1s, hw₁⟩))
            w₂ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h2s, hw₂⟩)) hw12
  -- Key list size bounds!
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) :=
    Finset.univ \ ((R e.1).image d ∪ (R e.2).image d)
  have hR_le_T : ∀ v, (R v).card ≤ (T_of F v).card := fun v =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hR_dec : ∀ y ∈ U, y ∈ Vcov M → (R y).card ≤ (T_of F y).card - 1 := by
    intro y _ hyM
    obtain ⟨a, haM, hya⟩ := mem_Vcov_iff.mp hyM
    have haT : a ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF haM, hya⟩
    have hsub : R y ⊆ (T_of F y).erase a := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 (h ▸ haM),
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1, (Finset.mem_filter.mp hc).2⟩⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem haT])
  have hR_T1 : ∀ y ∈ T₁, (R y).card ≤ U.card - 2 := by
    intro y hyT1
    have hyU := hT₁_sub hyT1
    have hTle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    by_cases hT : (T_of F y).card = U.card - 1
    · have := hR_dec y hyU (hMcov (Finset.mem_filter.mpr ⟨hyT1, hT⟩)); omega
    · have := hR_le_T y; omega
  -- CRUCIAL: |lists (x_star, y₀)| ≥ B.card because c_fresh ∈ (R x_star).image d ∩ (R y₀).image d!
  have hlist_star : B.card ≤ (lists (x_star, y₀)).card := by
    have ha₀R : a₀ ∈ R x_star := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₀F, ha₀_not_M⟩, hx_a₀⟩
    have hpR : ({y₀, w_star} : Finset (Fin n)) ∈ R y₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hy₀_pair w_star hw_star_er)).1, hw_star_notM⟩,
        Finset.mem_insert_self _ _⟩
    have hc1 : c_fresh ∈ (R x_star).image d := Finset.mem_image.mpr ⟨a₀, ha₀R, by
      rw [hd_F0 a₀ (Finset.mem_filter.mpr ⟨ha₀F, hy₀_not_a₀⟩)]; dsimp only [d₁]; rw [if_pos rfl]⟩
    have hc2 : c_fresh ∈ (R y₀).image d := Finset.mem_image.mpr ⟨{y₀, w_star}, hpR, by
      rw [hd_star w_star hw_star_er, hdS_star]⟩
    have hinter_pos : 1 ≤ ((R x_star).image d ∩ (R y₀).image d).card :=
      Finset.card_pos.mpr ⟨c_fresh, Finset.mem_inter.mpr ⟨hc1, hc2⟩⟩
    have hu := Finset.card_union_add_card_inter ((R x_star).image d) ((R y₀).image d)
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R x_star).image d ∪ (R y₀).image d))
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have h1 : ((R x_star).image d).card ≤ 2 := Finset.card_image_le.trans ((hR_le_T x_star).trans (hdb x_star hx_star))
    have h2 : ((R y₀).image d).card ≤ U.card - 2 := Finset.card_image_le.trans (hR_T1 y₀ (Finset.mem_insert_self _ _))
    change (lists (x_star, y₀)).card + ((R x_star).image d ∪ (R y₀).image d).card = n - 1 at hs
    omega
  -- Step 5: 3-tier Galvin orientation of G!
  let e_star : Fin n × Fin n := (x_star, y₀)
  have he_star_G : e_star ∈ G := D0_complete_crossG hB hsize hlin hcov hy₀_D0 hx_star
  -- Extract M_bot covering T₁ inside (B.erase x_star) ×ˢ T₁!
  have hhall_bot : ∀ S ⊆ T₁, S.card ≤ (S.biUnion (fun y => (B.erase x_star).filter (fun x => (x, y) ∈ G))).card := by
    intro S hS
    by_cases hS0 : S.card = 0
    · omega
    · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      have hyT1 := hS hyS
      have hhit : hitB_of F B y ≤ 1 := by
        rcases Finset.mem_insert.mp hyT1 with rfl | hyW
        · omega
        · have := (Finset.mem_filter.mp hyW).2; omega
      have hcol := hcolG y (hT₁_sub hyT1)
      have hdeg_er : B.card - 2 ≤ ((B.erase x_star).filter (fun x => (x, y) ∈ G)).card := by
        have hbij : (col G y).card = (B.filter (fun x => (x, y) ∈ G)).card :=
          Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hGsub (Finset.mem_filter.mp he).1)).1,
              (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp he).1⟩)
            (fun e₁ h₁ e₂ h₂ heq => Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
            (fun x hx => ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩)
        have hsub : (B.filter (fun x => (x, y) ∈ G)).erase x_star ⊆ (B.erase x_star).filter (fun x => (x, y) ∈ G) := fun x hx => by
          obtain ⟨hxne, hxf⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, (Finset.mem_filter.mp hxf).1⟩, (Finset.mem_filter.mp hxf).2⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_le (s := B.filter (fun x => (x, y) ∈ G)) (a := x_star)
        have h3 : (B.filter (fun x => (x, y) ∈ G)).card - 1 ≤ ((B.filter (fun x => (x, y) ∈ G)).erase x_star).card := by
          by_cases hmem : x_star ∈ B.filter (fun x => (x, y) ∈ G)
          · rw [Finset.card_erase_of_mem hmem]
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        omega
      have hS_le : S.card ≤ T₁.card := Finset.card_le_card hS
      exact (by omega : S.card ≤ ((B.erase x_star).filter (fun x => (x, y) ∈ G)).card).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem (fun y => (B.erase x_star).filter (fun x => (x, y) ∈ G)) hyS))
  obtain ⟨f_bot, hf_in, hf_inj⟩ := hall_inj T₁ (fun y => (B.erase x_star).filter (fun x => (x, y) ∈ G)) hhall_bot
  let M_bot : Finset (Fin n × Fin n) := T₁.attach.image (fun y => (f_bot y, y.1))
  have hMbot_G : M_bot ⊆ G := by
    intro e he; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (hf_in y)).2
  have hMbot_no_star : ∀ e ∈ M_bot, e.1 ≠ x_star := fun e he => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hf_in y)).1).1
  have hMbot_T1 : ∀ e ∈ M_bot, e.2 ∈ T₁ := fun e he => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he; exact y.2
  have hMbot_match : isMatching M_bot := by
    intro e₁ h₁ e₂ h₂ hne hadj
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rcases hadj with h1 | h2
    · exact hne (by have := hf_inj h1; rw [this])
    · exact hne (by have := Subtype.ext h2; rw [this])
  have he_star_not_Mbot : e_star ∉ M_bot := fun h => hMbot_no_star e_star h rfl
  let G'' := G \ insert e_star M_bot
  have hG''_sub : G'' ⊆ G := Finset.sdiff_subset
  have hG''_degL : ∀ x, (row G'' x).card ≤ B.card - 2 := fun x => by
    by_cases hxB : x ∈ B
    · have h1 := hrowG x hxB
      have h2 : (T_of F x).card = 2 := hreg2 x hxB
      have h3 : (row G'' x).card ≤ (row G x).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hG''_sub)
      omega
    · have h0 : row G'' x = ∅ := Finset.filter_eq_empty_iff.mpr fun e he hex =>
        hxB (hex ▸ (Finset.mem_product.mp (hGsub (hG''_sub he))).1)
      rw [h0, Finset.card_empty]; omega
  have hG''_degR : ∀ y, (col G'' y).card ≤ B.card - 2 := fun y => by
    by_cases hyU : y ∈ U
    · have hcol := hcolG y hyU
      by_cases hyT1 : y ∈ T₁
      · let f_y : Fin n × Fin n := (f_bot ⟨y, hyT1⟩, y)
        have hfy_M : f_y ∈ M_bot := Finset.mem_image.mpr ⟨⟨y, hyT1⟩, Finset.mem_attach _ _, rfl⟩
        have hfy_col : f_y ∈ col G y := Finset.mem_filter.mpr ⟨hMbot_G hfy_M, rfl⟩
        by_cases hy0 : y = y₀
        · have he_col : e_star ∈ col G y := Finset.mem_filter.mpr ⟨he_star_G, hy0.symm⟩
          have hfe_ne : f_y ≠ e_star := fun h => hMbot_no_star f_y hfy_M (congrArg Prod.fst h)
          have hsub : col G'' y ⊆ ((col G y).erase e_star).erase f_y := fun e he => by
            obtain ⟨heG'', hey⟩ := Finset.mem_filter.mp he
            obtain ⟨heG, henot⟩ := Finset.mem_sdiff.mp heG''
            exact Finset.mem_erase.mpr ⟨fun h => henot (Finset.mem_insert_of_mem (h ▸ hfy_M)),
              Finset.mem_erase.mpr ⟨fun h => henot (h ▸ Finset.mem_insert_self _ _), Finset.mem_filter.mpr ⟨heG, hey⟩⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfe_ne, hfy_col⟩),
              Finset.card_erase_of_mem he_col] at hc
          omega
        · have hyW : y ∈ W₁ := (Finset.mem_insert.mp hyT1).resolve_left hy0
          have hhit1 : hitB_of F B y = 1 := (Finset.mem_filter.mp hyW).2
          have hsub : col G'' y ⊆ (col G y).erase f_y := fun e he => by
            obtain ⟨heG'', hey⟩ := Finset.mem_filter.mp he
            obtain ⟨heG, henot⟩ := Finset.mem_sdiff.mp heG''
            exact Finset.mem_erase.mpr ⟨fun h => henot (Finset.mem_insert_of_mem (h ▸ hfy_M)), Finset.mem_filter.mpr ⟨heG, hey⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hfy_col] at hc
          omega
      · have hhit2 : 2 ≤ hitB_of F B y := by
          have hyne : y ≠ y₀ := fun h => hyT1 (h ▸ Finset.mem_insert_self _ _)
          have hne0 : hitB_of F B y ≠ 0 := fun h0 => by
            have hyD : y ∈ D0_of F B := Finset.mem_filter.mpr ⟨hyU, h0⟩
            rw [hy₀_eq] at hyD; exact hyne (Finset.mem_singleton.mp hyD)
          have hne1 : hitB_of F B y ≠ 1 := fun h1 =>
            hyT1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyne, hyU⟩, h1⟩))
          omega
        have h3 : (col G'' y).card ≤ (col G y).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hG''_sub)
        omega
    · have h0 : col G'' y = ∅ := Finset.filter_eq_empty_iff.mpr fun e he hey =>
        hyU (hey ▸ (Finset.mem_product.mp (hGsub (hG''_sub he))).2)
      rw [h0, Finset.card_empty]; omega
  obtain ⟨c'', hc''L, hc''R⟩ := E19AsympBlock.bipartite_edge_coloring G'' (B.card - 2) hG''_degL hG''_degR
  -- Relabel c'' so x_star's edges in G'' all have color < B.card - 5!
  let S_star : Finset (Fin (B.card - 2)) :=
    (G''.attach.filter (fun e => e.1.1 = x_star)).image c''
  have hS_star_le : S_star.card ≤ B.card - 5 := by
    have h1 : S_star.card ≤ (row G'' x_star).card := by
      have hbij : (G''.attach.filter (fun e => e.1.1 = x_star)).card = (row G'' x_star).card :=
        Finset.card_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
      exact Finset.card_image_le.trans (le_of_eq hbij)
    have hrow_star : (row G'' x_star).card ≤ (row G x_star).card - 1 := by
      have hsub : row G'' x_star ⊆ (row G x_star).erase e_star := fun e he => by
        obtain ⟨heG'', hex⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, henot⟩ := Finset.mem_sdiff.mp heG''
        exact Finset.mem_erase.mpr ⟨fun h => henot (h ▸ Finset.mem_insert_self _ _), Finset.mem_filter.mpr ⟨heG, hex⟩⟩
      have hc := Finset.card_le_card hsub
      have he_row : e_star ∈ row G x_star := Finset.mem_filter.mpr ⟨he_star_G, rfl⟩
      rw [Finset.card_erase_of_mem he_row] at hc; exact hc
    have hrg := hrowG x_star hx_star
    have h2 : (T_of F x_star).card = 2 := hreg2 x_star hx_star
    omega
  obtain ⟨π, hπ_inj, hπ_low⟩ := exists_push_low_inj S_star
  -- Define 3-tier rank on G (dual to directs: e loses to LOWER at x and HIGHER at y):
  -- 0 on e_star, B.card - 2 - (π(c'' e)).val ∈ [1, B.card - 2] on G'', B.card - 1 on M_bot!
  let rank (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_bot then B.card - 1
    else if h : e ∈ G'' then B.card - 2 - (π (c'' ⟨e, h⟩)).val
    else 0
  have hrank_adj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → adjacent e f → rank e ≠ rank f := by
    intro e he f hf hne hadj
    by_cases heM : e ∈ M_bot <;> by_cases hfM : f ∈ M_bot
    · exact (hMbot_match e heM f hfM hne hadj).elim
    · by_cases hfG : f ∈ G''
      · dsimp only [rank]; rw [if_pos heM, if_neg hfM, dif_pos hfG]; omega
      · dsimp only [rank]; rw [if_pos heM, if_neg hfM, dif_neg hfG]; omega
    · by_cases heG : e ∈ G''
      · dsimp only [rank]; rw [if_neg heM, dif_pos heG, if_pos hfM]; omega
      · dsimp only [rank]; rw [if_neg heM, dif_neg heG, if_pos hfM]; omega
    · by_cases heG : e ∈ G'' <;> by_cases hfG : f ∈ G''
      · dsimp only [rank]; rw [if_neg heM, dif_pos heG, if_neg hfM, dif_pos hfG]
        intro h
        have hlt1 := (π (c'' ⟨e, heG⟩)).isLt
        have hlt2 := (π (c'' ⟨f, hfG⟩)).isLt
        have hce : c'' ⟨e, heG⟩ = c'' ⟨f, hfG⟩ := hπ_inj (Fin.ext (by omega))
        have hne' : (⟨e, heG⟩ : ↥G'') ≠ ⟨f, hfG⟩ := fun hs => hne (congrArg Subtype.val hs)
        rcases hadj with h1 | h2
        · exact hc''L _ _ hne' h1 hce
        · exact hc''R _ _ hne' h2 hce
      · dsimp only [rank]; rw [if_neg heM, dif_pos heG, if_neg hfM, dif_neg hfG]
        have := (π (c'' ⟨e, heG⟩)).isLt; omega
      · dsimp only [rank]; rw [if_neg heM, dif_neg heG, if_neg hfM, dif_pos hfG]
        have := (π (c'' ⟨f, hfG⟩)).isLt; omega
      · have he_eq : e = e_star := by
          have : e ∈ insert e_star M_bot := by by_contra h; exact heG (Finset.mem_sdiff.mpr ⟨he, h⟩)
          exact (Finset.mem_insert.mp this).resolve_right heM
        have hf_eq : f = e_star := by
          have : f ∈ insert e_star M_bot := by by_contra h; exact hfG (Finset.mem_sdiff.mpr ⟨hf, h⟩)
          exact (Finset.mem_insert.mp this).resolve_right hfM
        exact (hne (he_eq.trans hf_eq.symm)).elim
  -- Call color_from_rank!
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨cG, hcGlist, hcG⟩ := color_from_rank G rank z0 hrank_adj lists (fun e he => by
    have hsplit : (G.filter (directs rank e)).card ≤
        (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card +
        (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card := by
      have hsub : G.filter (directs rank e) ⊆
          G.filter (fun f => f.1 = e.1 ∧ rank f < rank e) ∪
          G.filter (fun f => f.2 = e.2 ∧ rank e < rank f) := fun f hf => by
        obtain ⟨hfG, hdir⟩ := Finset.mem_filter.mp hf
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, h2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hxB := (Finset.mem_product.mp (hGsub he)).1
    have hyU := (Finset.mem_product.mp (hGsub he)).2
    have hlist_gen : B.card - 2 ≤ (lists e).card := by
      have hl := lists_card_ge R d e
      have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
      have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
      change n - 1 ≤ (lists e).card + (R e.1).card + (R e.2).card at hl
      omega
    have hrank_inj_row : Set.InjOn rank ((G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)) : Set (Fin n × Fin n)) :=
      fun f₁ h₁ f₂ h₂ heq => by
        by_contra hne
        exact hrank_adj f₁ (Finset.mem_filter.mp h₁).1 f₂ (Finset.mem_filter.mp h₂).1 hne
          (Or.inl ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm)) heq
    have hrank_inj_col : Set.InjOn rank ((G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)) : Set (Fin n × Fin n)) :=
      fun f₁ h₁ f₂ h₂ heq => by
        by_contra hne
        exact hrank_adj f₁ (Finset.mem_filter.mp h₁).1 f₂ (Finset.mem_filter.mp h₂).1 hne
          (Or.inr ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm)) heq
    have hrank_le_top : ∀ f, rank f ≤ B.card - 1 := fun f => by
      dsimp only [rank]; split_ifs <;> omega
    by_cases heM : e ∈ M_bot
    · -- Case 2: e ∈ M_bot (rank B.card - 1): 0 higher at y, ≤ deg_G(x) - 1 ≤ B.card - 5 lower at x!
      have hre : rank e = B.card - 1 := by dsimp only [rank]; rw [if_pos heM]
      have hcol0 : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f _ hf => by have := hrank_le_top f; omega)
      have hrow_le : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card ≤ (row G e.1).card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ rank f < rank e) ⊆ (row G e.1).erase e := fun f hf => by
          obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, hf1⟩⟩
        have hc := Finset.card_le_card hsub
        have he_row : e ∈ row G e.1 := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [Finset.card_erase_of_mem he_row] at hc; exact hc
      have hrg := hrowG e.1 hxB; have h2 : (T_of F e.1).card = 2 := hreg2 e.1 hxB
      omega
    · by_cases heG : e ∈ G''
      · -- Cases 3, 4, 5: e ∈ G'' (rank ∈ [1, B.card - 2])!
        have hre_ge1 : 1 ≤ rank e := by
          dsimp only [rank]; rw [if_neg heM, dif_pos heG]; have := (π (c'' ⟨e, heG⟩)).isLt; omega
        have hre_le : rank e ≤ B.card - 2 := by
          dsimp only [rank]; rw [if_neg heM, dif_pos heG]; omega
        by_cases hx_st : e.1 = x_star
        · -- Case 3: e.1 = x_star ⇒ rank e ≥ 4, lower at x* in {0} ∪ [4, rank e - 1]!
          have hre_st : 4 ≤ rank e := by
            dsimp only [rank]; rw [if_neg heM, dif_pos heG]
            have hmem : c'' ⟨e, heG⟩ ∈ S_star :=
              Finset.mem_image.mpr ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx_st⟩, rfl⟩
            have := hπ_low _ hmem; omega
          have hcol_le : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card ≤ B.card - 1 - rank e := by
            have hsub : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).image rank ⊆
                Finset.Ioc (rank e) (B.card - 1) := fun k hk => by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hf).2.2, hrank_le_top f⟩
            rw [← Finset.card_image_of_injOn hrank_inj_col]
            exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc])
          have hrow_le : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card ≤ rank e - 3 := by
            have hsub : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).image rank ⊆
                insert 0 (Finset.Ico 4 (rank e)) := fun k hk => by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
              obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
              by_cases hfM : f ∈ M_bot
              · exact (hMbot_no_star f hfM (hf1.trans hx_st)).elim
              · by_cases hfG'' : f ∈ G''
                · refine Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨?_, hlt⟩)
                  dsimp only [rank]; rw [if_neg hfM, dif_pos hfG'']
                  have hmem : c'' ⟨f, hfG''⟩ ∈ S_star :=
                    Finset.mem_image.mpr ⟨⟨f, hfG''⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf1.trans hx_st⟩, rfl⟩
                  have := hπ_low _ hmem; omega
                · have : rank f = 0 := by dsimp only [rank]; rw [if_neg hfM, dif_neg hfG'']
                  rw [this]; exact Finset.mem_insert_self _ _
            rw [← Finset.card_image_of_injOn hrank_inj_row]
            have hc := Finset.card_le_card hsub
            have hi := Finset.card_insert_le 0 (Finset.Ico 4 (rank e))
            rw [Nat.card_Ico] at hi
            omega
          omega
        · -- Cases 4 & 5: e.1 ≠ x_star ⇒ no rank 0 at e.1! Lower at e.1 in [1, rank e - 1]!
          have hrow_le : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card ≤ rank e - 1 := by
            have hsub : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).image rank ⊆
                Finset.Ico 1 (rank e) := fun k hk => by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
              obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
              by_cases hfM : f ∈ M_bot
              · have : rank f = B.card - 1 := by dsimp only [rank]; rw [if_pos hfM]
                omega
              · by_cases hfG'' : f ∈ G''
                · refine Finset.mem_Ico.mpr ⟨?_, hlt⟩
                  dsimp only [rank]; rw [if_neg hfM, dif_pos hfG'']
                  have := (π (c'' ⟨f, hfG''⟩)).isLt; omega
                · have hf_eq : f = e_star := by
                    have : f ∈ insert e_star M_bot := by by_contra h; exact hfG'' (Finset.mem_sdiff.mpr ⟨hfG, h⟩)
                    exact (Finset.mem_insert.mp this).resolve_right hfM
                  exact (hx_st (hf1.symm.trans (congrArg Prod.fst hf_eq))).elim
            rw [← Finset.card_image_of_injOn hrank_inj_row]
            exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
          by_cases hyT1 : e.2 ∈ T₁
          · -- Case 4: e.2 ∈ T₁ ⇒ higher at y in (rank e, B.card - 1], |lists e| ≥ B.card - 1!
            have hcol_le : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card ≤ B.card - 1 - rank e := by
              have hsub : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).image rank ⊆
                  Finset.Ioc (rank e) (B.card - 1) := fun k hk => by
                obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hf).2.2, hrank_le_top f⟩
              rw [← Finset.card_image_of_injOn hrank_inj_col]
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc])
            have hlist_T1 : B.card - 1 ≤ (lists e).card := by
              have hl := lists_card_ge R d e
              have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
              have hRy : (R e.2).card ≤ U.card - 2 := hR_T1 e.2 hyT1
              change n - 1 ≤ (lists e).card + (R e.1).card + (R e.2).card at hl
              omega
            omega
          · -- Case 5: e.2 ∉ T₁ ⇒ no rank B.card - 1 at e.2, so higher at y in (rank e, B.card - 2]!
            have hcol_le : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card ≤ B.card - 2 - rank e := by
              have hsub : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).image rank ⊆
                  Finset.Ioc (rank e) (B.card - 2) := fun k hk => by
                obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
                obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
                refine Finset.mem_Ioc.mpr ⟨hlt, ?_⟩
                by_cases hfM : f ∈ M_bot
                · exact (hyT1 (hf2 ▸ hMbot_T1 f hfM)).elim
                · by_cases hfG'' : f ∈ G''
                  · dsimp only [rank]; rw [if_neg hfM, dif_pos hfG'']; omega
                  · dsimp only [rank]; rw [if_neg hfM, dif_neg hfG'']; omega
              rw [← Finset.card_image_of_injOn hrank_inj_col]
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc])
            omega
      · -- Case 1: e = e_star (rank 0): 0 lower at x*, ≤ B.card - 1 higher at y₀, |lists e*| ≥ B.card!
        have he_eq : e = e_star := by
          have : e ∈ insert e_star M_bot := by by_contra h; exact heG (Finset.mem_sdiff.mpr ⟨he, h⟩)
          exact (Finset.mem_insert.mp this).resolve_right heM
        have hre : rank e = 0 := by dsimp only [rank]; rw [if_neg heM, dif_neg heG]
        have hrow0 : (G.filter (fun f => f.1 = e.1 ∧ rank f < rank e)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f _ hf => by omega)
        have hcol_le : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).card ≤ B.card - 1 := by
          have hsub : (G.filter (fun f => f.2 = e.2 ∧ rank e < rank f)).image rank ⊆
              Finset.Ioc 0 (B.card - 1) := fun k hk => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
            exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, hrank_le_top f⟩
          rw [← Finset.card_image_of_injOn hrank_inj_col]
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
        have hle_star : B.card ≤ (lists e).card := by rw [he_eq]; exact hlist_star
        omega)
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d
    (fun a ha c hc hne hmeet => hd_proper a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
    cG (fun e he => (Finset.mem_sdiff.mp (hcGlist e he)).2) hcG

