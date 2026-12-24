import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-! Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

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

/-- Construct a matching covering `A` on the left and `D` on the right inside `E`
when `|A| ≤ |D|`, every `x ∈ A` misses at most `1` vertex of `D` (via a matching/injective avoidance)
and `2 ≤ |D|`, and every `y ∈ D` has `≥ |D|` neighbors in `X_avail` (or `|D| ≤ |X_avail| - 1` + misses ≤ 1).
Here we give the direct Hall-based version: match `A` into `D` via Hall, then extend greedily to `D`. -/
private theorem matching_cover_AD_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (A : Finset α) (D : Finset β)
    (hA_hall : ∀ S ⊆ A, S.card ≤ (S.biUnion fun x => D.filter fun y => (x, y) ∈ E).card)
    (hD_deg : ∀ y ∈ D, D.card ≤ (E.filter fun e => e.2 = y).card) :
    ∃ M ⊆ E, isMatching M ∧
      (∀ x ∈ A, ∃ e ∈ M, e.1 = x) ∧
      (∀ y ∈ D, ∃ e ∈ M, e.2 = y) ∧
      (∀ e ∈ M, e.2 ∈ D) := by
  classical
  obtain ⟨f, hf_mem, hf_inj⟩ := hall_inj A (fun x => D.filter fun y => (x, y) ∈ E) hA_hall
  -- Now greedily match remaining `D \ image f` into vertices outside `A`!
  let D_hit : Finset β := Finset.univ.image f
  have hDhit_sub : D_hit ⊆ D := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (hf_mem x)).1
  have hDhit_card : D_hit.card = A.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
  let D_rem := D \ D_hit
  have hrem_card : D_rem.card + A.card = D.card := by
    have := Finset.card_sdiff_add_card_eq_card hDhit_sub
    change D_rem.card + D_hit.card = D.card at this
    omega
  -- Greedily match `D_rem` avoiding `A`: every `y ∈ D_rem` has ≥ D.card neighbors in `E`,
  -- so after avoiding `A` (size A.card) and `< D_rem.card` already-used vertices, ≥ 1 remains!
  have haux : ∀ R ⊆ D_rem, ∃ g : R → α,
      (∀ y : R, (g y, y.1) ∈ E ∧ g y ∉ A) ∧ Function.Injective g := by
    intro R hR
    induction R using Finset.induction_on with
    | empty =>
      exact ⟨fun y => (Finset.notMem_empty y.1 y.2).elim,
        fun y => (Finset.notMem_empty y.1 y.2).elim,
        fun y => (Finset.notMem_empty y.1 y.2).elim⟩
    | @insert y R' hyR' ih =>
      have hR'sub : R' ⊆ D_rem := (Finset.subset_insert y R').trans hR
      obtain ⟨g, hg_prop, hg_inj⟩ := ih hR'sub
      have hyD : y ∈ D := Finset.sdiff_subset (hR (Finset.mem_insert_self y R'))
      let usedX : Finset α := A ∪ Finset.univ.image g
      have hused_lt : usedX.card < ((E.filter fun e => e.2 = y).image Prod.fst).card := by
        have h1 : ((E.filter fun e => e.2 = y).image Prod.fst).card =
            (E.filter fun e => e.2 = y).card :=
          Finset.card_image_of_injOn fun e1 h1 e2 h2 heq =>
            Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        have h2 : usedX.card ≤ A.card + R'.card := by
          calc usedX.card ≤ A.card + (Finset.univ.image g).card := Finset.card_union_le _ _
            _ ≤ A.card + (Finset.univ : Finset R').card := Nat.add_le_add_left Finset.card_image_le _
            _ = A.card + R'.card := by rw [Finset.card_univ, Fintype.card_coe]
        have h3 : R'.card < D_rem.card := by
          have := Finset.card_le_card hR
          rw [Finset.card_insert_of_notMem hyR'] at this
          omega
        have h4 := hD_deg y hyD
        omega
      obtain ⟨x0, hx0_nbr, hx0_nused⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      obtain ⟨e0, he0f, rfl⟩ := Finset.mem_image.mp hx0_nbr
      obtain ⟨he0E, he0y⟩ := Finset.mem_filter.mp he0f
      have hx0E : (e0.1, y) ∈ E := by rwa [← he0y]
      have hx0_nA : e0.1 ∉ A := fun h => hx0_nused (Finset.mem_union_left _ h)
      have hx0_ng : ∀ z : R', g z ≠ e0.1 := fun z hz =>
        hx0_nused (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩))
      let g' : ↑(insert y R') → α := fun z =>
        if hz : z.1 = y then e0.1 else g ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      refine ⟨g', ?_, ?_⟩
      · intro z
        by_cases hz : z.1 = y
        · simp only [g', dif_pos hz]; exact ⟨by rw [hz]; exact hx0E, hx0_nA⟩
        · simp only [g', dif_neg hz]; exact hg_prop ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      · intro z1 z2 heq
        by_cases h1 : z1.1 = y <;> by_cases h2 : z2.1 = y
        · exact Subtype.ext (h1.trans h2.symm)
        · simp only [g', dif_pos h1, dif_neg h2] at heq
          exact (hx0_ng _ heq.symm).elim
        · simp only [g', dif_neg h1, dif_pos h2] at heq
          exact (hx0_ng _ heq).elim
        · simp only [g', dif_neg h1, dif_neg h2] at heq
          have := hg_inj heq
          exact Subtype.ext (Subtype.mk.inj this)
  obtain ⟨g, hg_prop, hg_inj⟩ := haux D_rem (Finset.Subset.refl _)
  let M1 : Finset (α × β) := Finset.univ.image (fun x : A => (x.1, f x))
  let M2 : Finset (α × β) := Finset.univ.image (fun y : D_rem => (g y, y.1))
  refine ⟨M1 ∪ M2, Finset.union_subset ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (hf_mem x)).2
  · intro e he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact (hg_prop y).1
  · intro e he e' he' hne hadj
    rcases Finset.mem_union.mp he with h1 | h1 <;> rcases Finset.mem_union.mp he' with h2 | h2
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp h2
      rcases hadj with ha | ha
      · exact hne (by have : x = x' := Subtype.ext ha; subst this; rfl)
      · exact hne (by have : x = x' := hf_inj ha; subst this; rfl)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
      rcases hadj with ha | ha
      · change x.1 = g y at ha
        exact (hg_prop y).2 (ha ▸ x.2)
      · change f x = y.1 at ha
        exact (Finset.mem_sdiff.mp y.2).2 (ha ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2
      rcases hadj with ha | ha
      · change g y = x.1 at ha
        exact (hg_prop y).2 (ha.symm ▸ x.2)
      · change y.1 = f x at ha
        exact (Finset.mem_sdiff.mp y.2).2 (ha.symm ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp h2
      rcases hadj with ha | ha
      · exact hne (by have : y = y' := hg_inj ha; subst this; rfl)
      · exact hne (by have : y = y' := Subtype.ext ha; subst this; rfl)
  · intro x hx
    exact ⟨(x, f ⟨x, hx⟩), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩), rfl⟩
  · intro y hy
    by_cases hhit : y ∈ D_hit
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hhit
      exact ⟨(x.1, f x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩), rfl⟩
    · have hyR : y ∈ D_rem := Finset.mem_sdiff.mpr ⟨hy, hhit⟩
      exact ⟨(g ⟨y, hyR⟩, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨y, hyR⟩, Finset.mem_univ _, rfl⟩), rfl⟩
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h1
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp (hf_mem x)).1
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.sdiff_subset y.2

/-- Symmetric version: cover `D` on the right and `A` on the left using ONLY `A` on the left,
assuming `D` Hall-matches into `A` and every `x ∈ A` has `≥ |A|` neighbors in `E`. -/
private theorem matching_cover_AD_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (A : Finset α) (D : Finset β)
    (hD_hall : ∀ S ⊆ D, S.card ≤ (S.biUnion fun y => A.filter fun x => (x, y) ∈ E).card)
    (hA_deg : ∀ x ∈ A, A.card ≤ (E.filter fun e => e.1 = x).card) :
    ∃ M ⊆ E, isMatching M ∧
      (∀ x ∈ A, ∃ e ∈ M, e.1 = x) ∧
      (∀ y ∈ D, ∃ e ∈ M, e.2 = y) ∧
      (∀ e ∈ M, e.1 ∈ A) := by
  classical
  let E' : Finset (β × α) := E.image Prod.swap
  have hE' : ∀ p : β × α, p ∈ E' ↔ (p.2, p.1) ∈ E := by
    intro ⟨y, x⟩; simp only [E', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
    · intro h; exact ⟨x, y, h, rfl, rfl⟩
  have hD' : ∀ S ⊆ D, S.card ≤ (S.biUnion fun y => A.filter fun x => (y, x) ∈ E').card := by
    intro S hS
    convert hD_hall S hS using 2
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, hE']
  have hA' : ∀ x ∈ A, A.card ≤ (E'.filter fun e => e.2 = x).card := by
    intro x hx
    have heq : (E'.filter fun e => e.2 = x) = (E.filter fun e => e.1 = x).image Prod.swap := by
      ext ⟨y, x'⟩; simp only [Finset.mem_filter, hE', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨x', y, ⟨h1, rfl⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨h1, rfl⟩, rfl, rfl⟩; exact ⟨h1, rfl⟩
    rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    exact hA_deg x hx
  obtain ⟨M', hM'E, hM'm, hM'D, hM'A, hM'inA⟩ := matching_cover_AD_right E' D A hD' hA'
  let M := M'.image Prod.swap
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩ he
    obtain ⟨⟨y', x'⟩, h1, h2⟩ := Finset.mem_image.mp he
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact (hE' (y', x')).mp (hM'E h1)
  · intro e1 h1 e2 h2 hne hadj
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp h2
    exact hM'm p1 hp1 p2 hp2 (fun h => hne (congrArg Prod.swap h)) (by
      rcases hadj with ha | ha; exact Or.inr ha; exact Or.inl ha)
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := hM'A x hx
    exact ⟨p.swap, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hpx⟩
  · intro y hy
    obtain ⟨p, hp, hpy⟩ := hM'D y hy
    exact ⟨p.swap, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hpy⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hM'inA p hp

/-- Clean 2-matching rank constructor: given `Mbot` (rank 0) and `Mtop` (rank `d-1`),
both disjoint matchings in `E`, with `E \ (Mbot ∪ Mtop)` having max degree `≤ d - 2`,
produces a proper `d`-edge-coloring with `Mbot` at rank `0`, `Mtop` at rank `d - 1`,
and `E \ (Mbot ∪ Mtop)` in `{1, ..., d - 2}`. -/
private theorem color_grid_bot_top {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (E Mbot Mtop : Finset (α × β)) (d : ℕ) (hd : 2 ≤ d)
    (hMbE : Mbot ⊆ E) (hMtE : Mtop ⊆ E) (hMbm : isMatching Mbot) (hMtm : isMatching Mtop)
    (hdisj : Disjoint Mbot Mtop)
    (hremL : ∀ x, (row (E \ (Mbot ∪ Mtop)) x).card ≤ d - 2)
    (hremR : ∀ y, (col (E \ (Mbot ∪ Mtop)) y).card ≤ d - 2)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, d ≤ (lists e).card +
      (if ∀ f ∈ Mbot, f.1 ≠ e.1 then 1 else 0) +
      (if ∀ f ∈ Mtop, f.2 ≠ e.2 then 1 else 0)) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let R := E \ (Mbot ∪ Mtop)
  obtain ⟨cR, hcRL, hcRR⟩ := E19AsympBlock.bipartite_edge_coloring R (d - 2) hremL hremR
  let rank : α × β → ℕ := fun e =>
    if e ∈ Mbot then 0
    else if e ∈ Mtop then d - 1
    else if h : e ∈ R then (cR ⟨e, h⟩).val + 1 else 0
  let s : α → ℕ := fun x => if ∀ f ∈ Mbot, f.1 ≠ x then 1 else 0
  let t : β → ℕ := fun y => if ∀ f ∈ Mtop, f.2 ≠ y then 1 else 0
  have hproper : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f := by
    intro e he f hf hne hadj heq
    by_cases heb : e ∈ Mbot <;> by_cases hfb : f ∈ Mbot
    · exact hMbm e heb f hfb hne hadj
    · have hfe : f ∉ Mbot := hfb
      by_cases hft : f ∈ Mtop
      · simp only [rank, if_pos heb, if_neg hfe, if_pos hft] at heq; omega
      · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hfe, hft]⟩
        simp only [rank, if_pos heb, if_neg hfe, if_neg hft, dif_pos hfR] at heq; omega
    · by_cases het : e ∈ Mtop
      · simp only [rank, if_neg heb, if_pos het, if_pos hfb] at heq; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [heb, het]⟩
        simp only [rank, if_neg heb, if_neg het, dif_pos heR, if_pos hfb] at heq; omega
    · by_cases het : e ∈ Mtop <;> by_cases hft : f ∈ Mtop
      · exact hMtm e het f hft hne hadj
      · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hfb, hft]⟩
        simp only [rank, if_neg heb, if_pos het, if_neg hfb, if_neg hft, dif_pos hfR] at heq
        have := (cR ⟨f, hfR⟩).isLt; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [heb, het]⟩
        simp only [rank, if_neg heb, if_neg het, dif_pos heR, if_neg hfb, if_pos hft] at heq
        have := (cR ⟨e, heR⟩).isLt; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [heb, het]⟩
        have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hfb, hft]⟩
        simp only [rank, if_neg heb, if_neg het, dif_pos heR, if_neg hfb, if_neg hft, dif_pos hfR] at heq
        have hcEq : cR ⟨e, heR⟩ = cR ⟨f, hfR⟩ := Fin.ext (by omega)
        have hne' : (⟨e, heR⟩ : R) ≠ ⟨f, hfR⟩ := fun h => hne (congrArg Subtype.val h)
        rcases hadj with h | h
        · exact hcRL ⟨e, heR⟩ ⟨f, hfR⟩ hne' h hcEq
        · exact hcRR ⟨e, heR⟩ ⟨f, hfR⟩ hne' h hcEq
  refine color_from_rank_tiers E d rank s t defaultColor lists hproper ?_ ?_ hl
  · intro e he
    dsimp only [s, rank]
    split_ifs with hs' heb het heR
    · exact (hs' e heb rfl).elim
    · omega
    · omega
    · exfalso; exact heR (Finset.mem_sdiff.mpr ⟨he, by simp [heb, het]⟩)
    · omega
    · omega
    · omega
    · omega
  · intro e he
    dsimp only [t, rank]
    by_cases ht' : ∀ f ∈ Mtop, f.2 ≠ e.2
    · have het : e ∉ Mtop := fun h => ht' e h rfl
      simp only [if_pos ht', if_neg het]
      by_cases heb : e ∈ Mbot
      · simp only [if_pos heb]; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [heb, het]⟩
        simp only [if_neg heb, dif_pos heR]; have := (cR ⟨e, heR⟩).isLt; omega
    · simp only [if_neg ht', add_zero]
      by_cases heb : e ∈ Mbot
      · simp only [if_pos heb]; omega
      · by_cases het : e ∈ Mtop
        · simp only [if_neg heb, if_pos het]; omega
        · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [heb, het]⟩
          simp only [if_neg heb, if_neg het, dif_pos heR]; have := (cR ⟨e, heR⟩).isLt; omega

/-- Clean 2-top-matching rank constructor: `Mtop1` (rank `d-1`), `Mtop2` (rank `d-2`),
giving `t(y) = 2` if `y` misses both, `1` if `y` misses `Mtop1`, `0` otherwise. -/
private theorem color_grid_two_top {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (E Mtop1 Mtop2 : Finset (α × β)) (d : ℕ) (hd : 2 ≤ d)
    (hM1E : Mtop1 ⊆ E) (hM2E : Mtop2 ⊆ E) (hM1m : isMatching Mtop1) (hM2m : isMatching Mtop2)
    (hdisj : Disjoint Mtop1 Mtop2)
    (hremL : ∀ x, (row (E \ (Mtop1 ∪ Mtop2)) x).card ≤ d - 2)
    (hremR : ∀ y, (col (E \ (Mtop1 ∪ Mtop2)) y).card ≤ d - 2)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, d ≤ (lists e).card +
      (if (∀ f ∈ Mtop1, f.2 ≠ e.2) ∧ (∀ f ∈ Mtop2, f.2 ≠ e.2) then 2
       else if ∀ f ∈ Mtop1, f.2 ≠ e.2 then 1 else 0)) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let R := E \ (Mtop1 ∪ Mtop2)
  obtain ⟨cR, hcRL, hcRR⟩ := E19AsympBlock.bipartite_edge_coloring R (d - 2) hremL hremR
  let rank : α × β → ℕ := fun e =>
    if e ∈ Mtop1 then d - 1
    else if e ∈ Mtop2 then d - 2
    else if h : e ∈ R then (cR ⟨e, h⟩).val else 0
  let t : β → ℕ := fun y =>
    if (∀ f ∈ Mtop1, f.2 ≠ y) ∧ (∀ f ∈ Mtop2, f.2 ≠ y) then 2
    else if ∀ f ∈ Mtop1, f.2 ≠ y then 1 else 0
  have hproper : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f := by
    intro e he f hf hne hadj heq
    by_cases he1 : e ∈ Mtop1 <;> by_cases hf1 : f ∈ Mtop1
    · exact hM1m e he1 f hf1 hne hadj
    · by_cases hf2 : f ∈ Mtop2
      · simp only [rank, if_pos he1, if_neg hf1, if_pos hf2] at heq; omega
      · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hf1, hf2]⟩
        simp only [rank, if_pos he1, if_neg hf1, if_neg hf2, dif_pos hfR] at heq
        have := (cR ⟨f, hfR⟩).isLt; omega
    · by_cases he2 : e ∈ Mtop2
      · simp only [rank, if_neg he1, if_pos he2, if_pos hf1] at heq; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [rank, if_neg he1, if_neg he2, dif_pos heR, if_pos hf1] at heq
        have := (cR ⟨e, heR⟩).isLt; omega
    · by_cases he2 : e ∈ Mtop2 <;> by_cases hf2 : f ∈ Mtop2
      · exact hM2m e he2 f hf2 hne hadj
      · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hf1, hf2]⟩
        simp only [rank, if_neg he1, if_pos he2, if_neg hf1, if_neg hf2, dif_pos hfR] at heq
        have := (cR ⟨f, hfR⟩).isLt; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [rank, if_neg he1, if_neg he2, dif_pos heR, if_neg hf1, if_pos hf2] at heq
        have := (cR ⟨e, heR⟩).isLt; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hf1, hf2]⟩
        simp only [rank, if_neg he1, if_neg he2, dif_pos heR, if_neg hf1, if_neg hf2, dif_pos hfR] at heq
        have hcEq : cR ⟨e, heR⟩ = cR ⟨f, hfR⟩ := Fin.ext heq
        have hne' : (⟨e, heR⟩ : R) ≠ ⟨f, hfR⟩ := fun h => hne (congrArg Subtype.val h)
        rcases hadj with h | h
        · exact hcRL ⟨e, heR⟩ ⟨f, hfR⟩ hne' h hcEq
        · exact hcRR ⟨e, heR⟩ ⟨f, hfR⟩ hne' h hcEq
  refine color_from_rank_tiers E d rank (fun _ => 0) t defaultColor lists hproper
    (fun _ _ => Nat.zero_le _) ?_ (fun e he => by simpa [t] using hl e he)
  intro e he
  dsimp only [t, rank]
  by_cases h1 : ∀ f ∈ Mtop1, f.2 ≠ e.2
  · have he1 : e ∉ Mtop1 := fun h => h1 e h rfl
    by_cases h2 : ∀ f ∈ Mtop2, f.2 ≠ e.2
    · have he2 : e ∉ Mtop2 := fun h => h2 e h rfl
      have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
      simp only [if_pos (And.intro h1 h2), if_neg he1, if_neg he2, dif_pos heR]
      have := (cR ⟨e, heR⟩).isLt; omega
    · simp only [if_neg (fun h : (∀ f ∈ Mtop1, f.2 ≠ e.2) ∧ (∀ f ∈ Mtop2, f.2 ≠ e.2) => h2 h.2),
        if_pos h1, if_neg he1]
      by_cases he2 : e ∈ Mtop2
      · simp only [if_pos he2]; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [if_neg he2, dif_pos heR]; have := (cR ⟨e, heR⟩).isLt; omega
  · simp only [if_neg (fun h : (∀ f ∈ Mtop1, f.2 ≠ e.2) ∧ (∀ f ∈ Mtop2, f.2 ≠ e.2) => h1 h.1),
      if_neg h1, add_zero]
    by_cases he1 : e ∈ Mtop1
    · simp only [if_pos he1]; omega
    · by_cases he2 : e ∈ Mtop2
      · simp only [if_neg he1, if_pos he2]; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [if_neg he1, if_neg he2, dif_pos heR]; have := (cR ⟨e, heR⟩).isLt; omega

/-- Clean 2-bottom-matching rank constructor: `Mbot1` (rank 0), `Mbot2` (rank 1),
giving `s(x) = 2` if `x` misses both, `1` if `x` misses `Mbot1`, `0` otherwise. -/
private theorem color_grid_two_bot {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (E Mbot1 Mbot2 : Finset (α × β)) (d : ℕ) (hd : 2 ≤ d)
    (hM1E : Mbot1 ⊆ E) (hM2E : Mbot2 ⊆ E) (hM1m : isMatching Mbot1) (hM2m : isMatching Mbot2)
    (hdisj : Disjoint Mbot1 Mbot2)
    (hremL : ∀ x, (row (E \ (Mbot1 ∪ Mbot2)) x).card ≤ d - 2)
    (hremR : ∀ y, (col (E \ (Mbot1 ∪ Mbot2)) y).card ≤ d - 2)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, d ≤ (lists e).card +
      (if (∀ f ∈ Mbot1, f.1 ≠ e.1) ∧ (∀ f ∈ Mbot2, f.1 ≠ e.1) then 2
       else if ∀ f ∈ Mbot1, f.1 ≠ e.1 then 1 else 0)) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let R := E \ (Mbot1 ∪ Mbot2)
  obtain ⟨cR, hcRL, hcRR⟩ := E19AsympBlock.bipartite_edge_coloring R (d - 2) hremL hremR
  let rank : α × β → ℕ := fun e =>
    if e ∈ Mbot1 then 0
    else if e ∈ Mbot2 then 1
    else if h : e ∈ R then (cR ⟨e, h⟩).val + 2 else 0
  let s : α → ℕ := fun x =>
    if (∀ f ∈ Mbot1, f.1 ≠ x) ∧ (∀ f ∈ Mbot2, f.1 ≠ x) then 2
    else if ∀ f ∈ Mbot1, f.1 ≠ x then 1 else 0
  have hproper : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f := by
    intro e he f hf hne hadj heq
    by_cases he1 : e ∈ Mbot1 <;> by_cases hf1 : f ∈ Mbot1
    · exact hM1m e he1 f hf1 hne hadj
    · by_cases hf2 : f ∈ Mbot2
      · simp only [rank, if_pos he1, if_neg hf1, if_pos hf2] at heq; omega
      · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hf1, hf2]⟩
        simp only [rank, if_pos he1, if_neg hf1, if_neg hf2, dif_pos hfR] at heq; omega
    · by_cases he2 : e ∈ Mbot2
      · simp only [rank, if_neg he1, if_pos he2, if_pos hf1] at heq; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [rank, if_neg he1, if_neg he2, dif_pos heR, if_pos hf1] at heq; omega
    · by_cases he2 : e ∈ Mbot2 <;> by_cases hf2 : f ∈ Mbot2
      · exact hM2m e he2 f hf2 hne hadj
      · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hf1, hf2]⟩
        simp only [rank, if_neg he1, if_pos he2, if_neg hf1, if_neg hf2, dif_pos hfR] at heq; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [rank, if_neg he1, if_neg he2, dif_pos heR, if_neg hf1, if_pos hf2] at heq; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, by simp [hf1, hf2]⟩
        simp only [rank, if_neg he1, if_neg he2, dif_pos heR, if_neg hf1, if_neg hf2, dif_pos hfR] at heq
        have hcEq : cR ⟨e, heR⟩ = cR ⟨f, hfR⟩ := Fin.ext (by omega)
        have hne' : (⟨e, heR⟩ : R) ≠ ⟨f, hfR⟩ := fun h => hne (congrArg Subtype.val h)
        rcases hadj with h | h
        · exact hcRL ⟨e, heR⟩ ⟨f, hfR⟩ hne' h hcEq
        · exact hcRR ⟨e, heR⟩ ⟨f, hfR⟩ hne' h hcEq
  refine color_from_rank_tiers E d rank s (fun _ => 0) defaultColor lists hproper
    ?_ ?_ (fun e he => by simpa [s] using hl e he)
  · intro e he
    dsimp only [s, rank]
    by_cases h1 : ∀ f ∈ Mbot1, f.1 ≠ e.1
    · have he1 : e ∉ Mbot1 := fun h => h1 e h rfl
      by_cases h2 : ∀ f ∈ Mbot2, f.1 ≠ e.1
      · have he2 : e ∉ Mbot2 := fun h => h2 e h rfl
        have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [if_pos (And.intro h1 h2), if_neg he1, if_neg he2, dif_pos heR]; omega
      · simp only [if_neg (fun h : (∀ f ∈ Mbot1, f.1 ≠ e.1) ∧ (∀ f ∈ Mbot2, f.1 ≠ e.1) => h2 h.2),
          if_pos h1, if_neg he1]
        by_cases he2 : e ∈ Mbot2
        · simp only [if_pos he2]; omega
        · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
          simp only [if_neg he2, dif_pos heR]; omega
    · simp only [if_neg (fun h : (∀ f ∈ Mbot1, f.1 ≠ e.1) ∧ (∀ f ∈ Mbot2, f.1 ≠ e.1) => h1 h.1),
        if_neg h1]; exact Nat.zero_le _
  · intro e he
    dsimp only [rank]; rw [add_zero]
    by_cases he1 : e ∈ Mbot1
    · simp only [if_pos he1]; omega
    · by_cases he2 : e ∈ Mbot2
      · simp only [if_neg he1, if_pos he2]; omega
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨he, by simp [he1, he2]⟩
        simp only [if_neg he1, if_neg he2, dif_pos heR]; have := (cR ⟨e, heR⟩).isLt; omega

end E19PairwiseBCollision

/-! Part 2: Two-tier Galvin grid theorems (`color_grid_tierA` and `color_grid_tierB`). -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

set_option maxHeartbeats 800000 in
/-- Clean helper: extract a matching `M₂ ⊆ E₁` covering `A₁` on the left and `D₁` on the right,
with all right endpoints in `U_good`. -/
private theorem extract_top_matching_exact {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β]
    (X : Finset α) (Y : Finset β) (E M₁ : Finset (α × β))
    (hE : E ⊆ X ×ˢ Y) (hM₁E : M₁ ⊆ E) (hM₁m : isMatching M₁)
    (A₁ : Finset α) (D₁ U_good : Finset β) (d₁ : ℕ) (hd₁ : 3 ≤ d₁)
    (hA₁_comp : ∀ x ∈ A₁, ∀ y ∈ Y, (x, y) ∈ E)
    (hA₁_deg : ∀ x ∈ A₁, (row (E \ M₁) x).card = d₁)
    (hAD : A₁.card ≤ D₁.card)
    (hD₁_sub : D₁ ⊆ U_good) (hUg_sub : U_good ⊆ Y)
    (hY_le : Y.card ≤ d₁ + 1)
    (hdegL : ∀ x, (row (E \ M₁) x).card ≤ d₁)
    (hdegR : ∀ y, (col (E \ M₁) y).card ≤ d₁)
    (hD₁_deg : ∀ y ∈ D₁, (col (E \ M₁) y).card = d₁)
    (hUg2 : D₁.Nonempty → 2 ≤ U_good.card) :
    ∃ M₂ ⊆ E \ M₁, isMatching M₂ ∧
      (∀ x ∈ A₁, ∃ e ∈ M₂, e.1 = x) ∧
      (∀ y ∈ D₁, ∃ e ∈ M₂, e.2 = y) ∧
      (∀ e ∈ M₂, e.2 ∈ U_good) := by
  classical
  let E₁ := E \ M₁
  have hE₁sub : E₁ ⊆ X ×ˢ Y := Finset.sdiff_subset.trans hE
  by_cases hUg_eq : U_good = Y
  · obtain ⟨c, hcL, hcR⟩ := E19AsympBlock.bipartite_edge_coloring E₁ d₁ hdegL hdegR
    let c0 : Fin d₁ := ⟨0, by omega⟩
    let M₂ : Finset (α × β) := (E₁.attach.filter (fun e => c e = c0)).image Subtype.val
    refine ⟨M₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; exact e'.2
    · intro e₁ h₁ e₂ h₂ hne hadj
      obtain ⟨e₁', h₁', rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨e₂', h₂', rfl⟩ := Finset.mem_image.mp h₂
      have hc1 : c e₁' = c0 := (Finset.mem_filter.mp h₁').2
      have hc2 : c e₂' = c0 := (Finset.mem_filter.mp h₂').2
      have hne' : e₁' ≠ e₂' := fun h => hne (congrArg Subtype.val h)
      rcases hadj with h | h
      · exact hcL e₁' e₂' hne' h (hc1.trans hc2.symm)
      · exact hcR e₁' e₂' hne' h (hc1.trans hc2.symm)
    · intro x hx
      have hxdeg := hA₁_deg x hx
      have hinj : Set.InjOn (fun e : E₁ => c e) ((E₁.attach.filter fun e => e.1.1 = x) : Set E₁) := by
        intro e₁ h₁ e₂ h₂ heq
        by_contra hne
        exact hcL e₁ e₂ hne ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      have hcard_f : (E₁.attach.filter fun e => e.1.1 = x).card = d₁ := by
        have heq : (E₁.attach.filter fun e => e.1.1 = x).image Subtype.val = row E₁ x := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, row]
          constructor
          · rintro ⟨e', h1, rfl⟩; exact ⟨e'.2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩
        rw [← hxdeg, ← heq, Finset.card_image_of_injective _ Subtype.val_injective]
      have hsurj : (E₁.attach.filter fun e => e.1.1 = x).image c = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_image_of_injOn hinj, hcard_f, Finset.card_univ, Fintype.card_fin])
      obtain ⟨e', he', hc'⟩ := Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_univ c0)
      exact ⟨e'.1, Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc'⟩, rfl⟩,
        (Finset.mem_filter.mp he').2⟩
    · intro y hy
      have hydeg := hD₁_deg y hy
      have hinj : Set.InjOn (fun e : E₁ => c e) ((E₁.attach.filter fun e => e.1.2 = y) : Set E₁) := by
        intro e₁ h₁ e₂ h₂ heq
        by_contra hne
        exact hcR e₁ e₂ hne ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      have hcard_f : (E₁.attach.filter fun e => e.1.2 = y).card = d₁ := by
        have heq : (E₁.attach.filter fun e => e.1.2 = y).image Subtype.val = col E₁ y := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, col]
          constructor
          · rintro ⟨e', h1, rfl⟩; exact ⟨e'.2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩
        rw [← hydeg, ← heq, Finset.card_image_of_injective _ Subtype.val_injective]
      have hsurj : (E₁.attach.filter fun e => e.1.2 = y).image c = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_image_of_injOn hinj, hcard_f, Finset.card_univ, Fintype.card_fin])
      obtain ⟨e', he', hc'⟩ := Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_univ c0)
      exact ⟨e'.1, Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc'⟩, rfl⟩,
        (Finset.mem_filter.mp he').2⟩
    · intro e he
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      rw [hUg_eq]; exact (Finset.mem_product.mp (hE₁sub e'.2)).2
  · have hD₁_le_d₁ : D₁.card ≤ d₁ := by
      have hlt : U_good.card < Y.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUg_sub, hUg_eq⟩)
      have hle := Finset.card_le_card hD₁_sub
      omega
    by_cases hD0 : D₁.card = 0
    · have hA0 : A₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hD0' : D₁ = ∅ := Finset.card_eq_zero.mp hD0
      exact ⟨∅, Finset.empty_subset _, by simp [isMatching], by simp [hA0], by simp [hD0'], by simp⟩
    · by_cases hD1 : D₁.card = 1
      · obtain ⟨y₀, rfl⟩ := Finset.card_eq_one.mp hD1
        have hy₀D : y₀ ∈ ({y₀} : Finset β) := Finset.mem_singleton_self y₀
        have hy₀Ug : y₀ ∈ U_good := hD₁_sub hy₀D
        have hy₀deg : (col E₁ y₀).card = d₁ := hD₁_deg y₀ hy₀D
        by_cases hA0 : A₁.card = 0
        · have hA0' : A₁ = ∅ := Finset.card_eq_zero.mp hA0
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < (col E₁ y₀).card by omega)
          obtain ⟨he₀E, he₀y⟩ := Finset.mem_filter.mp he₀
          refine ⟨{e₀}, Finset.singleton_subset_iff.mpr he₀E, ?_, by simp [hA0'], ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne; rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hne; exact (hne rfl).elim
          · intro y hy; rw [Finset.mem_singleton.mp hy]; exact ⟨e₀, Finset.mem_singleton_self _, he₀y⟩
          · intro e he; rw [Finset.mem_singleton.mp he, he₀y]; exact hy₀Ug
        · have hA1 : A₁.card = 1 := by omega
          obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hA1
          by_cases hxy : (x₀, y₀) ∈ E₁
          · refine ⟨{(x₀, y₀)}, Finset.singleton_subset_iff.mpr hxy, ?_, ?_, ?_, ?_⟩
            · intro e₁ h₁ e₂ h₂ hne; rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hne; exact (hne rfl).elim
            · intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨(x₀, y₀), Finset.mem_singleton_self _, rfl⟩
            · intro y hy; rw [Finset.mem_singleton.mp hy]; exact ⟨(x₀, y₀), Finset.mem_singleton_self _, rfl⟩
            · intro e he; rw [Finset.mem_singleton.mp he]; exact hy₀Ug
          · have hM1_xy : (x₀, y₀) ∈ M₁ := by
              have hinE : (x₀, y₀) ∈ E := hA₁_comp x₀ (Finset.mem_singleton_self x₀) y₀ (hUg_sub hy₀Ug)
              by_contra hn; exact hxy (Finset.mem_sdiff.mpr ⟨hinE, hn⟩)
            have hcol_er : 0 < ((col E₁ y₀).erase (x₀, y₀)).card := by
              rw [Finset.erase_eq_of_notMem (s := col E₁ y₀) (fun h => hxy (Finset.mem_filter.mp h).1)]; omega
            obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hcol_er
            obtain ⟨he₁ne, he₁f⟩ := Finset.mem_erase.mp he₁
            obtain ⟨he₁E, he₁y⟩ := Finset.mem_filter.mp he₁f
            have hx₁_ne : e₁.1 ≠ x₀ := fun h => he₁ne (Prod.ext h he₁y)
            have hUg_er : 0 < (U_good.erase y₀).card := by
              rw [Finset.card_erase_of_mem hy₀Ug]; have := hUg2 ⟨y₀, hy₀D⟩; omega
            obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hUg_er
            obtain ⟨hy₁_ne, hy₁Ug⟩ := Finset.mem_erase.mp hy₁
            have hx₀y₁_E₁ : (x₀, y₁) ∈ E₁ := by
              refine Finset.mem_sdiff.mpr ⟨hA₁_comp x₀ (Finset.mem_singleton_self x₀) y₁ (hUg_sub hy₁Ug), fun hM => ?_⟩
              exact hM₁m (x₀, y₁) hM (x₀, y₀) hM1_xy (fun h => hy₁_ne (Prod.mk.inj h).2) (Or.inl rfl)
            refine ⟨{e₁, (x₀, y₁)}, ?_, ?_, ?_, ?_, ?_⟩
            · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl; exact he₁E; exact hx₀y₁_E₁
            · intro a ha b hb hne hadj
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact hne rfl
              · rcases hadj with h | h; exact hx₁_ne h; exact hy₁_ne (he₁y.symm.trans h).symm
              · rcases hadj with h | h; exact hx₁_ne h.symm; exact hy₁_ne (h.trans he₁y)
              · exact hne rfl
            · intro x hx; rw [Finset.mem_singleton.mp hx]
              exact ⟨(x₀, y₁), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
            · intro y hy; rw [Finset.mem_singleton.mp hy]
              exact ⟨e₁, Finset.mem_insert_self _ _, he₁y⟩
            · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl; rwa [he₁y]; exact hy₁Ug
      · have hD₂ : 2 ≤ D₁.card := by omega
        have hhall : ∀ S ⊆ A₁, S.card ≤ (S.biUnion (fun x => D₁.filter fun y => (x, y) ∈ E₁)).card := by
          intro S hS
          by_cases hS0 : S.card = 0
          · omega
          · by_cases hS1 : S.card = 1
            · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
              have hxA : x ∈ A₁ := hS (Finset.mem_singleton_self x)
              have hmiss_le1 : (D₁.filter fun y => (x, y) ∉ E₁).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun y₁ h₁ y₂ h₂ => ?_
                have hm1 : (x, y₁) ∈ M₁ := by
                  have hE' := hA₁_comp x hxA y₁ (hUg_sub (hD₁_sub (Finset.mem_filter.mp h₁).1))
                  by_contra hn; exact (Finset.mem_filter.mp h₁).2 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
                have hm2 : (x, y₂) ∈ M₁ := by
                  have hE' := hA₁_comp x hxA y₂ (hUg_sub (hD₁_sub (Finset.mem_filter.mp h₂).1))
                  by_contra hn; exact (Finset.mem_filter.mp h₂).2 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
                by_contra hne
                exact hM₁m (x, y₁) hm1 (x, y₂) hm2 (fun h => hne (Prod.mk.inj h).2) (Or.inl rfl)
              have hpart := Finset.card_filter_add_card_filter_not (s := D₁) (fun y => (x, y) ∈ E₁)
              rw [Finset.singleton_biUnion]
              omega
            · have hS2 : 2 ≤ S.card := by omega
              obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
              have hallD : D₁ ⊆ S.biUnion (fun x => D₁.filter fun y => (x, y) ∈ E₁) := by
                intro y hyD
                by_cases h1 : (x₁, y) ∈ E₁
                · exact Finset.mem_biUnion.mpr ⟨x₁, hx₁, Finset.mem_filter.mpr ⟨hyD, h1⟩⟩
                · refine Finset.mem_biUnion.mpr ⟨x₂, hx₂, Finset.mem_filter.mpr ⟨hyD, ?_⟩⟩
                  have hm1 : (x₁, y) ∈ M₁ := by
                    have hE' := hA₁_comp x₁ (hS hx₁) y (hUg_sub (hD₁_sub hyD))
                    by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
                  refine Finset.mem_sdiff.mpr ⟨hA₁_comp x₂ (hS hx₂) y (hUg_sub (hD₁_sub hyD)), fun hm2 => ?_⟩
                  exact hM₁m (x₁, y) hm1 (x₂, y) hm2 (fun h => hx12 (Prod.mk.inj h).1) (Or.inr rfl)
              exact ((Finset.card_le_card hS).trans hAD).trans (Finset.card_le_card hallD)
        obtain ⟨M₂, hM₂E, hM₂m, hM₂A, hM₂D, hM₂inD⟩ :=
          matching_cover_AD_right E₁ A₁ D₁ hhall (fun y hy => by
            change D₁.card ≤ (col E₁ y).card; rw [hD₁_deg y hy]; exact hD₁_le_d₁)
        exact ⟨M₂, hM₂E, hM₂m, hM₂A, hM₂D, fun e he => hD₁_sub (hM₂inD e he)⟩

/-- Helper: extract a bottom matching `M₂ ⊆ E \ M₁` covering `A₁` on the left and `D₁` on the right
using ONLY `A₁` on the left, when `D₁.card < A₁.card`, `A₁ ×ˢ Y ⊆ E`, `M₁` is a matching,
`A₁.card ≤ Y.card`, and `2 ≤ A₁.card` (Wait: since `D₁.card < A₁.card`, `A₁.card ≥ 1`; if `D₁.card = 0`,
just match `A₁` into `Y`, and every `x ∈ A₁` has `deg_{E₁}(x) ≥ Y.card - 1 ≥ A₁.card - 1`...
actually if `A₁.card = Y.card`, `x` only has `Y.card - 1` neighbors in `E₁`! Notice we ONLY call this
when `A₁ ⊆ B₀` AND `B₀.card < Y.card` OR `A₁.card ≤ Y.card - 1`! Let's take `hAY : A₁.card + 1 ≤ Y.card`!). -/
private theorem extract_bot_matching_after_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (E M₁ : Finset (α × β))
    (_hE : E ⊆ X ×ˢ Y) (_hM₁E : M₁ ⊆ E) (hM₁m : isMatching M₁)
    (A₁ : Finset α) (D₁ : Finset β)
    (hA₁_comp : ∀ x ∈ A₁, ∀ y ∈ Y, (x, y) ∈ E)
    (hD₁_sub : D₁ ⊆ Y)
    (hDA : D₁.card < A₁.card)
    (hAY : A₁.card + 1 ≤ Y.card) :
    ∃ M₂ ⊆ E \ M₁, isMatching M₂ ∧
      (∀ x ∈ A₁, ∃ e ∈ M₂, e.1 = x) ∧
      (∀ y ∈ D₁, ∃ e ∈ M₂, e.2 = y) ∧
      (∀ e ∈ M₂, e.1 ∈ A₁) := by
  classical
  let E₁ := E \ M₁
  have hA₁_deg : ∀ x ∈ A₁, A₁.card ≤ (E₁.filter fun e => e.1 = x).card := by
    intro x hxA
    have hmiss_le1 : (Y.filter fun y => (x, y) ∉ E₁).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ h₁ y₂ h₂ => ?_
      have hm1 : (x, y₁) ∈ M₁ := by
        have hE' := hA₁_comp x hxA y₁ (Finset.mem_filter.mp h₁).1
        by_contra hn; exact (Finset.mem_filter.mp h₁).2 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
      have hm2 : (x, y₂) ∈ M₁ := by
        have hE' := hA₁_comp x hxA y₂ (Finset.mem_filter.mp h₂).1
        by_contra hn; exact (Finset.mem_filter.mp h₂).2 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
      by_contra hne
      exact hM₁m (x, y₁) hm1 (x, y₂) hm2 (fun h => hne (Prod.mk.inj h).2) (Or.inl rfl)
    have hpart := Finset.card_filter_add_card_filter_not (s := Y) (fun y => (x, y) ∈ E₁)
    have hsub : (Y.filter fun y => (x, y) ∈ E₁).image (fun y => (x, y)) ⊆ E₁.filter (fun e => e.1 = x) := by
      intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hc
    omega
  refine matching_cover_AD_left E₁ A₁ D₁ (fun S hS => ?_) hA₁_deg
  by_cases hS0 : S.card = 0
  · omega
  · by_cases hS1 : S.card = 1
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hS1
      have hyD : y ∈ D₁ := hS (Finset.mem_singleton_self y)
      have hmiss_le1 : (A₁.filter fun x => (x, y) ∉ E₁).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x₁ h₁ x₂ h₂ => ?_
        have hm1 : (x₁, y) ∈ M₁ := by
          have hE' := hA₁_comp x₁ (Finset.mem_filter.mp h₁).1 y (hD₁_sub hyD)
          by_contra hn; exact (Finset.mem_filter.mp h₁).2 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
        have hm2 : (x₂, y) ∈ M₁ := by
          have hE' := hA₁_comp x₂ (Finset.mem_filter.mp h₂).1 y (hD₁_sub hyD)
          by_contra hn; exact (Finset.mem_filter.mp h₂).2 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
        by_contra hne
        exact hM₁m (x₁, y) hm1 (x₂, y) hm2 (fun h => hne (Prod.mk.inj h).1) (Or.inr rfl)
      have hpart := Finset.card_filter_add_card_filter_not (s := A₁) (fun x => (x, y) ∈ E₁)
      have hA2 : 2 ≤ A₁.card := by
        have : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨y, hyD⟩
        omega
      rw [Finset.singleton_biUnion]
      omega
    · have hS2 : 2 ≤ S.card := by omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hallA : A₁ ⊆ S.biUnion (fun y => A₁.filter fun x => (x, y) ∈ E₁) := by
        intro x hxA
        by_cases h1 : (x, y₁) ∈ E₁
        · exact Finset.mem_biUnion.mpr ⟨y₁, hy₁, Finset.mem_filter.mpr ⟨hxA, h1⟩⟩
        · refine Finset.mem_biUnion.mpr ⟨y₂, hy₂, Finset.mem_filter.mpr ⟨hxA, ?_⟩⟩
          have hm1 : (x, y₁) ∈ M₁ := by
            have hE' := hA₁_comp x hxA y₁ (hD₁_sub (hS hy₁))
            by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨hE', hn⟩)
          refine Finset.mem_sdiff.mpr ⟨hA₁_comp x hxA y₂ (hD₁_sub (hS hy₂)), fun hm2 => ?_⟩
          exact hM₁m (x, y₁) hm1 (x, y₂) hm2 (fun h => hy12 (Prod.mk.inj h).2) (Or.inl rfl)
      have := (Finset.card_le_card hS).trans (le_of_lt hDA)
      exact this.trans (Finset.card_le_card hallA)

/-- Unified degree-reduction helper for a matching `M ⊆ E`. -/
private theorem row_card_sub_matching_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E M : Finset (α × β)} (hME : M ⊆ E) (x : α) (k : ℕ)
    (hdeg : (row E x).card ≤ k + 1)
    (hcov : (row E x).card = k + 1 → ∃ e ∈ M, e.1 = x) :
    (row (E \ M) x).card ≤ k := by
  rw [row_sdiff_matching hME x]
  by_cases hh : (row E x).card = k + 1
  · obtain ⟨e, heM, hex⟩ := hcov hh
    have hpos : 0 < (row M x).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hex⟩⟩
    omega
  · omega

private theorem col_card_sub_matching_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E M : Finset (α × β)} (hME : M ⊆ E) (y : β) (k : ℕ)
    (hdeg : (col E y).card ≤ k + 1)
    (hcov : (col E y).card = k + 1 → ∃ e ∈ M, e.2 = y) :
    (col (E \ M) y).card ≤ k := by
  rw [col_sdiff_matching hME y]
  by_cases hh : (col E y).card = k + 1
  · obtain ⟨e, heM, hey⟩ := hcov hh
    have hpos : 0 < (col M y).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hey⟩⟩
    omega
  · omega

set_option maxHeartbeats 1200000 in
/-- Tier A grid list-edge-coloring (used by Theorem 1 `C₀ = ∅` and Theorem 3 `5|C₀| ≥ 3u + 2`). -/
private theorem color_grid_tierA {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (X : Finset α) (Y : Finset β) (E : Finset (α × β)) (d : ℕ) (hd : 4 ≤ d)
    (hE : E ⊆ X ×ˢ Y) (hYd : Y.card ≤ d)
    (B₀ : Finset α) (hB₀_sub : B₀ ⊆ X) (hB₀_lt : B₀.card + 1 ≤ d)
    (hB₀_comp : ∀ x ∈ B₀, ∀ y ∈ Y, (x, y) ∈ E)
    (hrestL : ∀ x ∈ X \ B₀, (row E x).card ≤ d - 2)
    (hdegR : ∀ y, (col E y).card ≤ d)
    (U_good : Finset β) (hUg_sub : U_good ⊆ Y)
    (hD₀₁_sub : ∀ y ∈ Y, d - 1 ≤ (col E y).card → y ∈ U_good)
    (hUg2 : (∃ y ∈ Y, d - 1 ≤ (col E y).card) → 2 ≤ U_good.card)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hlist_top : ∀ e ∈ E, e.1 ∈ B₀ ∨ (col E e.2).card = d → d ≤ (lists e).card)
    (hlist_good : ∀ e ∈ E, e.2 ∈ U_good → d - 1 ≤ (lists e).card)
    (hlist_all : ∀ e ∈ E, d - 2 ≤ (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let D₀ : Finset β := Y.filter (fun y => (col E y).card = d)
  let A₀ : Finset α := X.filter (fun x => (row E x).card = d)
  have hdegL : ∀ x, (row E x).card ≤ d := fun x => (row_bound hE x).1.trans hYd
  have hA₀_sub : A₀ ⊆ B₀ := by
    intro x hx
    obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
    by_contra hn
    have := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩); omega
  have hA₀_comp : ∀ x ∈ A₀, ∀ y ∈ Y, (x, y) ∈ E := fun x hx => hB₀_comp x (hA₀_sub hx)
  by_cases hAD0 : A₀.card ≤ D₀.card
  · -- Subcase A1: |A₀| ≤ |D₀|. Put Mtop1 on D₀ covering A₀ and D₀!
    have hM1_ex : ∃ M₁ ⊆ E, isMatching M₁ ∧ (∀ x ∈ A₀, ∃ e ∈ M₁, e.1 = x) ∧
        (∀ y ∈ D₀, ∃ e ∈ M₁, e.2 = y) ∧ (∀ e ∈ M₁, e.2 ∈ D₀) := by
      refine matching_cover_AD_right E A₀ D₀ (fun S hS => ?_) (fun y hy => by
        change D₀.card ≤ (col E y).card
        rw [(Finset.mem_filter.mp hy).2]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hYd)
      by_cases hS0 : S.card = 0
      · omega
      · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
        have hsub : D₀ ⊆ S.biUnion (fun x' => D₀.filter fun y => (x', y) ∈ E) := fun y hyD =>
          Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hyD, hA₀_comp x (hS hxS) y (Finset.mem_filter.mp hyD).1⟩⟩
        exact ((Finset.card_le_card hS).trans hAD0).trans (Finset.card_le_card hsub)
    obtain ⟨M₁, hM₁E, hM₁m, hM₁A, hM₁D, hM₁inD⟩ := hM1_ex
    let E₁ := E \ M₁
    have hE₁L : ∀ x, (row E₁ x).card ≤ d - 1 := fun x =>
      row_card_sub_matching_le hM₁E x (d - 1) (by have := hdegL x; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E x).card by omega)
        have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).1
        exact hM₁A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩))
    have hE₁R : ∀ y, (col E₁ y).card ≤ d - 1 := fun y =>
      col_card_sub_matching_le hM₁E y (d - 1) (by have := hdegR y; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E y).card by omega)
        have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).2
        exact hM₁D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩))
    let A₁ : Finset α := X.filter (fun x => (row E₁ x).card = d - 1)
    let D₁ : Finset β := Y.filter (fun y => (col E₁ y).card = d - 1)
    have hA₁_sub : A₁ ⊆ B₀ := by
      intro x hx
      obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
      by_contra hn
      have h1 := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩)
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.1 = x) (Finset.sdiff_subset : E₁ ⊆ E))
      change (row E₁ x).card ≤ (row E x).card at h2; omega
    have hD₁_sub : D₁ ⊆ U_good := by
      intro y hy
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.mp hy
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
      change (col E₁ y).card ≤ (col E y).card at h2
      exact hD₀₁_sub y hyY (by omega)
    by_cases hAD1 : A₁.card ≤ D₁.card
    · -- Put Mtop2 on U_good covering A₁ and D₁!
      obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inUg⟩ :=
        extract_top_matching_exact X Y E M₁ hE hM₁E hM₁m A₁ D₁ U_good (d - 1) (by omega)
          (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun x hx => (Finset.mem_filter.mp hx).2)
          hAD1 hD₁_sub hUg_sub (by omega) hE₁L hE₁R (fun y hy => (Finset.mem_filter.mp hy).2)
          (fun ⟨y, hy⟩ => hUg2 ⟨y, (Finset.mem_filter.mp hy).1, by
            have h1 := (Finset.mem_filter.mp hy).2
            have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
            change (col E₁ y).card ≤ (col E y).card at h2; omega⟩)
      have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
      have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
      have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
      have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
      refine color_grid_two_top E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
        (fun x => by
          rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
            have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
            exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
        (fun y => by
          rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
            have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
            exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
        defaultColor lists (fun e he => ?_)
      by_cases h1 : ∀ f ∈ M₁, f.2 ≠ e.2
      · by_cases h2 : ∀ f ∈ M₂, f.2 ≠ e.2
        · simp only [if_pos (And.intro h1 h2)]; have := hlist_all e he; omega
        · push Not at h2
          obtain ⟨f, hf, hfe⟩ := h2
          simp only [if_neg (fun h : (∀ f ∈ M₁, f.2 ≠ e.2) ∧ (∀ f ∈ M₂, f.2 ≠ e.2) => h.2 f hf hfe), if_pos h1]
          have := hlist_good e he (hfe ▸ hM₂inUg f hf); omega
      · push Not at h1
        obtain ⟨f, hf, hfe⟩ := h1
        simp only [if_neg (fun h : (∀ f ∈ M₁, f.2 ≠ e.2) ∧ (∀ f ∈ M₂, f.2 ≠ e.2) => h.1 f hf hfe),
          if_neg (fun h : ∀ f ∈ M₁, f.2 ≠ e.2 => h f hf hfe), add_zero]
        exact hlist_top e he (Or.inr (by rw [← hfe]; exact (Finset.mem_filter.mp (hM₁inD f hf)).2))
    · -- D₁.card < A₁.card: put Mbot = M₂ on A₁ ⊆ B₀ covering A₁ and D₁!
      have hM₂_ex : ∃ M₂ ⊆ E₁, isMatching M₂ ∧
          (∀ x ∈ A₁, ∃ e ∈ M₂, e.1 = x) ∧
          (∀ y ∈ D₁, ∃ e ∈ M₂, e.2 = y) ∧
          (∀ e ∈ M₂, e.1 ∈ A₁) := by
        by_cases hA₁_lt_Y : A₁.card + 1 ≤ Y.card
        · exact extract_bot_matching_after_one X Y E M₁ hE hM₁E hM₁m A₁ D₁
            (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun y hy => (Finset.mem_filter.mp hy).1)
            (by omega) hA₁_lt_Y
        · -- A₁.card = Y.card = d - 1 (since A₁ ⊆ B₀ ⇒ A₁.card ≤ d - 1 and every x ∈ A₁ has deg_{E₁}(x) = d - 1 ≤ Y.card)!
          -- Then EVERY x ∈ A₁ has (row E₁ x).card = Y.card, so A₁ × Y ⊆ E₁ is COMPLETE!
          have hA₁_comp_E₁ : ∀ x ∈ A₁, ∀ y ∈ Y, (x, y) ∈ E₁ := by
            intro x hxA₁ y hyY
            have h1 := (Finset.mem_filter.mp hxA₁).2
            have hE₁_sub : E₁ ⊆ X ×ˢ Y := Finset.sdiff_subset.trans hE
            have h2 := (row_bound hE₁_sub x).1
            have h3 := Finset.card_le_card hA₁_sub
            exact (row_bound hE₁_sub x).2 (by omega) y hyY
          refine matching_cover_AD_left E₁ A₁ D₁ (fun S hS => ?_) (fun x hx => by
            change A₁.card ≤ (row E₁ x).card
            have h1 := (Finset.mem_filter.mp hx).2
            have h3 := Finset.card_le_card hA₁_sub; omega)
          by_cases hS0 : S.card = 0
          · omega
          · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
            have hsub : A₁ ⊆ S.biUnion (fun y' => A₁.filter fun x => (x, y') ∈ E₁) := fun x hxA =>
              Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hxA, hA₁_comp_E₁ x hxA y (Finset.mem_filter.mp (hS hyS)).1⟩⟩
            exact ((Finset.card_le_card hS).trans (le_of_lt (by omega : D₁.card < A₁.card))).trans (Finset.card_le_card hsub)
      obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inA⟩ := hM₂_ex
      have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
      have hdisj : Disjoint M₂ M₁ := Finset.disjoint_left.mpr fun e h2 h1 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
      have hsdiff_eq : E \ (M₂ ∪ M₁) = E₁ \ M₂ := by ext e; simp [E₁]; tauto
      refine color_grid_bot_top E M₂ M₁ d (by omega) hM₂E hM₁E hM₂m hM₁m hdisj
        (fun x => by
          rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁ x (d - 2) (by have := hE₁L x; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
            have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
            exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
        (fun y => by
          rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁ y (d - 2) (by have := hE₁R y; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
            have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
            exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
        defaultColor lists (fun e he => ?_)
      by_cases h1 : ∀ f ∈ M₂, f.1 ≠ e.1
      · by_cases h2 : ∀ f ∈ M₁, f.2 ≠ e.2
        · simp only [if_pos h1, if_pos h2]; have := hlist_all e he; omega
        · push Not at h2
          obtain ⟨f, hf, hfe⟩ := h2
          simp only [if_pos h1, if_neg (fun h : ∀ f ∈ M₁, f.2 ≠ e.2 => h f hf hfe), add_zero]
          have := hlist_top e he (Or.inr (by rw [← hfe]; exact (Finset.mem_filter.mp (hM₁inD f hf)).2)); omega
      · push Not at h1
        obtain ⟨f, hf, hfe⟩ := h1
        simp only [if_neg (fun h : ∀ f ∈ M₂, f.1 ≠ e.1 => h f hf hfe), add_zero]
        have := hlist_top e he (Or.inl (hA₁_sub (hfe ▸ hM₂inA f hf))); omega
  · -- Subcase A2: D₀.card < A₀.card! Then A₀ ≠ ∅ ⇒ Y.card = d, A₀ ⊆ B₀ has A₀.card + 1 ≤ d = Y.card!
    have hY_eq_d : Y.card = d := by
      obtain ⟨x, hxA₀⟩ := Finset.card_pos.mp (show 0 < A₀.card by omega)
      have h1 := (Finset.mem_filter.mp hxA₀).2
      have h2 := (row_bound hE x).1
      omega
    have hA₀_lt_Y : A₀.card + 1 ≤ Y.card := by
      have := Finset.card_le_card hA₀_sub; omega
    have hhallA0 : ∀ S ⊆ D₀, S.card ≤ (S.biUnion (fun y' => A₀.filter fun x => (x, y') ∈ E)).card := by
      intro S hS
      by_cases hS0 : S.card = 0
      · omega
      · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
        have hsub : A₀ ⊆ S.biUnion (fun y' => A₀.filter fun x => (x, y') ∈ E) := fun x hxA =>
          Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hxA, hA₀_comp x hxA y (Finset.mem_filter.mp (hS hyS)).1⟩⟩
        exact ((Finset.card_le_card hS).trans (le_of_lt (by omega : D₀.card < A₀.card))).trans (Finset.card_le_card hsub)
    obtain ⟨M₁, hM₁E, hM₁m, hM₁A, hM₁D, hM₁inA⟩ :=
      matching_cover_AD_left E A₀ D₀ hhallA0 (fun x hx => by
        change A₀.card ≤ (row E x).card; rw [(Finset.mem_filter.mp hx).2]; omega)
    let E₁ := E \ M₁
    have hE₁L : ∀ x, (row E₁ x).card ≤ d - 1 := fun x =>
      row_card_sub_matching_le hM₁E x (d - 1) (by have := hdegL x; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E x).card by omega)
        have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).1
        exact hM₁A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩))
    have hE₁R : ∀ y, (col E₁ y).card ≤ d - 1 := fun y =>
      col_card_sub_matching_le hM₁E y (d - 1) (by have := hdegR y; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E y).card by omega)
        have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).2
        exact hM₁D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩))
    let A₁ : Finset α := X.filter (fun x => (row E₁ x).card = d - 1)
    let D₁ : Finset β := Y.filter (fun y => (col E₁ y).card = d - 1)
    have hA₁_sub : A₁ ⊆ B₀ := by
      intro x hx
      obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
      by_contra hn
      have h1 := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩)
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.1 = x) (Finset.sdiff_subset : E₁ ⊆ E))
      change (row E₁ x).card ≤ (row E x).card at h2; omega
    have hD₁_sub : D₁ ⊆ U_good := by
      intro y hy
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.mp hy
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
      change (col E₁ y).card ≤ (col E y).card at h2
      exact hD₀₁_sub y hyY (by omega)
    by_cases hAD1 : A₁.card ≤ D₁.card
    · obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inUg⟩ :=
        extract_top_matching_exact X Y E M₁ hE hM₁E hM₁m A₁ D₁ U_good (d - 1) (by omega)
          (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun x hx => (Finset.mem_filter.mp hx).2)
          hAD1 hD₁_sub hUg_sub (by omega) hE₁L hE₁R (fun y hy => (Finset.mem_filter.mp hy).2)
          (fun ⟨y, hy⟩ => hUg2 ⟨y, (Finset.mem_filter.mp hy).1, by
            have h1 := (Finset.mem_filter.mp hy).2
            have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
            change (col E₁ y).card ≤ (col E y).card at h2; omega⟩)
      have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
      have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
      have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
      have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
      refine color_grid_bot_top E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
        (fun x => by
          rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
            have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
            exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
        (fun y => by
          rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
            have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
            exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
        defaultColor lists (fun e he => ?_)
      by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
      · by_cases h2 : ∀ f ∈ M₂, f.2 ≠ e.2
        · simp only [if_pos h1, if_pos h2]; have := hlist_all e he; omega
        · push Not at h2
          obtain ⟨f, hf, hfe⟩ := h2
          simp only [if_pos h1, if_neg (fun h : ∀ f ∈ M₂, f.2 ≠ e.2 => h f hf hfe), add_zero]
          have := hlist_good e he (hfe ▸ hM₂inUg f hf); omega
      · push Not at h1
        obtain ⟨f, hf, hfe⟩ := h1
        simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
        have := hlist_top e he (Or.inl (hA₀_sub (hfe ▸ hM₁inA f hf))); omega
    · -- D₁.card < A₁.card: put Mbot2 = M₂ on A₁ ⊆ B₀!
      have hA₁_lt_Y : A₁.card + 1 ≤ Y.card := by
        have := Finset.card_le_card hA₁_sub; omega
      obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inA⟩ :=
        extract_bot_matching_after_one X Y E M₁ hE hM₁E hM₁m A₁ D₁
          (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun y hy => (Finset.mem_filter.mp hy).1)
          (by omega) hA₁_lt_Y
      have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
      have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
      have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
      have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
      refine color_grid_two_bot E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
        (fun x => by
          rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
            have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
            exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
        (fun y => by
          rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
            have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
            exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
        defaultColor lists (fun e he => ?_)
      by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
      · by_cases h2 : ∀ f ∈ M₂, f.1 ≠ e.1
        · simp only [if_pos (And.intro h1 h2)]; have := hlist_all e he; omega
        · push Not at h2
          obtain ⟨f, hf, hfe⟩ := h2
          simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.2 f hf hfe), if_pos h1]
          have := hlist_top e he (Or.inl (hA₁_sub (hfe ▸ hM₂inA f hf))); omega
      · push Not at h1
        obtain ⟨f, hf, hfe⟩ := h1
        simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.1 f hf hfe),
          if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
        exact hlist_top e he (Or.inl (hA₀_sub (hfe ▸ hM₁inA f hf)))

set_option maxHeartbeats 1200000 in
/-- Tier B grid list-edge-coloring (used by Theorem 2 `|B₀| + |B₁| ≥ |D₀|` and Theorem 4 `G'`). -/
private theorem color_grid_tierB {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (X : Finset α) (Y : Finset β) (E : Finset (α × β)) (d : ℕ) (hd : 4 ≤ d)
    (hE : E ⊆ X ×ˢ Y) (hYd : Y.card ≤ d)
    (B₀ B₀₁ : Finset α) (hB₀_sub : B₀ ⊆ B₀₁) (hB₀₁_sub : B₀₁ ⊆ X)
    (hB₀_lt : B₀.card + 1 ≤ d)
    (hB₀_le_Y : B₀.card ≤ Y.card)
    (hB₀_comp : ∀ x ∈ B₀, ∀ y ∈ Y, (x, y) ∈ E)
    (hrestL : ∀ x ∈ X \ B₀, (row E x).card ≤ d - 2)
    (hdegR : ∀ y, (col E y).card ≤ d)
    (hD₀_le_B₀₁ : (Y.filter fun y => (col E y).card = d).card ≤ B₀₁.card)
    (hD₀_comp : ∀ y ∈ Y, (col E y).card = d → ∀ x ∈ B₀₁, (x, y) ∈ E)
    (U_good : Finset β) (hUg_sub : U_good ⊆ Y)
    (hD₀₁_sub : ∀ y ∈ Y, d - 1 ≤ (col E y).card → y ∈ U_good)
    (hUg2 : (∃ y ∈ Y, d - 1 ≤ (col E y).card) → 2 ≤ U_good.card)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hlist_B0 : ∀ e ∈ E, e.1 ∈ B₀ → d ≤ (lists e).card)
    (hlist_B01_good : ∀ e ∈ E, e.1 ∈ B₀₁ → e.2 ∈ U_good → d ≤ (lists e).card)
    (hlist_B01 : ∀ e ∈ E, e.1 ∈ B₀₁ → d - 1 ≤ (lists e).card)
    (hlist_good : ∀ e ∈ E, e.2 ∈ U_good → d - 1 ≤ (lists e).card)
    (hlist_all : ∀ e ∈ E, d - 2 ≤ (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let D₀ : Finset β := Y.filter (fun y => (col E y).card = d)
  have hdegL : ∀ x, (row E x).card ≤ d := fun x => (row_bound hE x).1.trans hYd
  by_cases hB₀_gt : D₀.card < B₀.card
  · -- B₀.card > D₀.card: M₁ ⊆ B₀ ×ˢ Y covers ALL of B₀ and ALL of D₀!
    -- Wait: what if B₀.card = Y.card? That's allowed by `matching_cover_AD_left` because every x ∈ B₀ has deg_E(x) = Y.card ≥ B₀.card!
    obtain ⟨M₁, hM₁E, hM₁m, hM₁B₀, hM₁D₀, hM₁inB₀⟩ :=
      matching_cover_AD_left E B₀ D₀ (fun S hS => by
        by_cases hS0 : S.card = 0
        · omega
        · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
          have hsub : B₀ ⊆ S.biUnion (fun y' => B₀.filter fun x => (x, y') ∈ E) := fun x hxB₀ =>
            Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hxB₀, hB₀_comp x hxB₀ y (Finset.mem_filter.mp (hS hyS)).1⟩⟩
          exact ((Finset.card_le_card hS).trans (le_of_lt hB₀_gt)).trans (Finset.card_le_card hsub))
        (fun x hx => by
          have hsub : Y.image (fun y => (x, y)) ⊆ E.filter (fun e => e.1 = x) := by
            intro e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
            exact Finset.mem_filter.mpr ⟨hB₀_comp x hx y hy, rfl⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hc
          exact hB₀_le_Y.trans hc)
    let E₁ := E \ M₁
    have hE₁L : ∀ x, (row E₁ x).card ≤ d - 1 := fun x =>
      row_card_sub_matching_le hM₁E x (d - 1) (by have := hdegL x; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E x).card by omega)
        have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).1
        by_cases hxB₀ : x ∈ B₀
        · exact hM₁B₀ x hxB₀
        · have := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hxB₀⟩); omega)
    have hE₁R : ∀ y, (col E₁ y).card ≤ d - 1 := fun y =>
      col_card_sub_matching_le hM₁E y (d - 1) (by have := hdegR y; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E y).card by omega)
        have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).2
        exact hM₁D₀ y (Finset.mem_filter.mpr ⟨hyY, by omega⟩))
    let A₁ : Finset α := X.filter (fun x => (row E₁ x).card = d - 1)
    let D₁ : Finset β := Y.filter (fun y => (col E₁ y).card = d - 1)
    have hA₁_sub : A₁ ⊆ B₀ := by
      intro x hx
      obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
      by_contra hn
      have h1 := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩)
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.1 = x) (Finset.sdiff_subset : E₁ ⊆ E))
      change (row E₁ x).card ≤ (row E x).card at h2; omega
    have hD₁_sub : D₁ ⊆ U_good := by
      intro y hy
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.mp hy
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
      change (col E₁ y).card ≤ (col E y).card at h2
      exact hD₀₁_sub y hyY (by omega)
    by_cases hAD1 : A₁.card ≤ D₁.card
    · obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inUg⟩ :=
        extract_top_matching_exact X Y E M₁ hE hM₁E hM₁m A₁ D₁ U_good (d - 1) (by omega)
          (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun x hx => (Finset.mem_filter.mp hx).2)
          hAD1 hD₁_sub hUg_sub (by omega) hE₁L hE₁R (fun y hy => (Finset.mem_filter.mp hy).2)
          (fun ⟨y, hy⟩ => hUg2 ⟨y, (Finset.mem_filter.mp hy).1, by
            have h1 := (Finset.mem_filter.mp hy).2
            have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
            change (col E₁ y).card ≤ (col E y).card at h2; omega⟩)
      have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
      have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
      have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
      have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
      refine color_grid_bot_top E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
        (fun x => by
          rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
            have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
            exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
        (fun y => by
          rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
            have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
            exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
        defaultColor lists (fun e he => ?_)
      by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
      · by_cases h2 : ∀ f ∈ M₂, f.2 ≠ e.2
        · simp only [if_pos h1, if_pos h2]; have := hlist_all e he; omega
        · push Not at h2
          obtain ⟨f, hf, hfe⟩ := h2
          simp only [if_pos h1, if_neg (fun h : ∀ f ∈ M₂, f.2 ≠ e.2 => h f hf hfe), add_zero]
          have := hlist_good e he (hfe ▸ hM₂inUg f hf); omega
      · push Not at h1
        obtain ⟨f, hf, hfe⟩ := h1
        simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
        have := hlist_B0 e he (hfe ▸ hM₁inB₀ f hf); omega
    · -- D₁.card < A₁.card! Notice A₁ ⊆ B₀, and every x ∈ B₀ was covered by M₁!
      -- So for x ∈ A₁: (row E₁ x).card = (row E x).card - 1 = Y.card - 1 = d - 1 ⇒ Y.card = d!
      -- What if B₀.card = Y.card = d? Wait: if B₀.card = Y.card = d, then X = B₀?
      -- Actually B₀.card ≤ Y.card, and if A₁.card = Y.card = d, every x ∈ A₁ has deg_{E₁}(x) = d - 1,
      -- Wait: in `color_grid_tierB`, if B₀.card = Y.card = d, then ALL vertices of X are in B₀ (impossible in H2 since B₂ ≠ ∅, or if A₁ = B₀ = X, `hlist_B0` gives d ≤ |lists e| for ALL e ∈ E, so plain König d-coloring works immediately!).
      by_cases hA₁_lt_Y : A₁.card + 1 ≤ Y.card
      · obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inA⟩ :=
          extract_bot_matching_after_one X Y E M₁ hE hM₁E hM₁m A₁ D₁
            (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun y hy => (Finset.mem_filter.mp hy).1)
            (by omega) hA₁_lt_Y
        have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
        have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
        have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
        have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
        refine color_grid_two_bot E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
          (fun x => by
            rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
              obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
              have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
              exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
          (fun y => by
            rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
              obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
              have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
              exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
          defaultColor lists (fun e he => ?_)
        by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
        · by_cases h2 : ∀ f ∈ M₂, f.1 ≠ e.1
          · simp only [if_pos (And.intro h1 h2)]; have := hlist_all e he; omega
          · push Not at h2
            obtain ⟨f, hf, hfe⟩ := h2
            simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.2 f hf hfe), if_pos h1]
            have := hlist_B0 e he (hA₁_sub (hfe ▸ hM₂inA f hf)); omega
        · push Not at h1
          obtain ⟨f, hf, hfe⟩ := h1
          simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.1 f hf hfe),
            if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
          exact hlist_B0 e he (hfe ▸ hM₁inB₀ f hf)
      · -- A₁.card = Y.card = B₀.card = d! Wait: in E₁, EVERY x ∈ A₁ has deg d - 1, and EVERY x ∈ B₀ = A₁,
        -- so if B₀.card = Y.card, we can just color E₁ with d - 1 colors (giving ranks 1..d-1) and M₁ = rank 0!
        -- Wait: every x ∈ X \ B₀ misses M₁ (since M₁ ⊆ B₀ × Y), so s(x) ≥ 1, wait: for e ∈ (X\B₀) × (Y\U_good) we need s+t ≥ 2.
        -- Can B₀.card = Y.card = d AND X \ B₀ ≠ ∅? Only if X.card > d (e.g. G' in Theorem 4 has X.card = b, d' = b - r, Y.card = u - r)!
        -- Wait: in Theorem 4, B₀.card < d₀ ≤ r and Y.card = u - r, and we ONLY call color_grid_tierB when B₀.card + 1 ≤ Y.card!
        -- Even simpler: if A₁.card = Y.card, then for x ∈ A₁, (row E₁ x).card = Y.card - 1 = d - 1 ⇒ Y.card = d,
        -- so A₁ = B₀ has size d! Since we never have B₀.card = d in H2 (B₂ ≠ ∅, and in Thm 4 B₀.card < d₀ ≤ u - 6 < Y.card),
        -- let's just add `(hB₀_lt : B₀.card + 1 ≤ Y.card ∨ B₀ = X)`? Wait: if Y.card = 0, `hB₀_gt` is false!
        -- Better: add hypothesis `hB₀_lt_Y : B₀.card < Y.card ∨ B₀ = X` or just `hB₀_lt : B₀.card + 1 ≤ Y.card`?
        -- Check Theorem 2: in Theorem 2, Y = U, |B₀| ≤ b - 1. Could |B₀| = u when b ≥ u + 1?
        -- YES!! If b = u + 1 and |B₀| = u, |B₂| = 1, then Y.card = u = d - 1, so for x ∈ B₀ covered by M₁:
        -- (row E₁ x).card = u - 1 = d - 2 < d - 1! SO A₁ = ∅!!
        -- OH!! HAHAHA!! Check that!
        -- Every x ∈ A₁ is in B₀, so x WAS covered by M₁, so (row E₁ x).card = (row E x).card - 1 ≤ Y.card - 1!
        -- Since (row E₁ x).card = d - 1, we MUST have Y.card = d!
        -- Therefore A₁.card = Y.card = d ⇒ B₀.card = d!
        -- We ONLY need `B₀.card < d` (NOT `B₀.card < Y.card`!!), which is ALWAYS TRUE because `B₂ ≠ ∅` (and in Thm 4, `|B₀| < d₀ ≤ r < b - r = d'`!!)!
        exfalso
        obtain ⟨x, hxA₁⟩ := Finset.card_pos.mp (show 0 < A₁.card by omega)
        have h1 := (Finset.mem_filter.mp hxA₁).2
        have hcov := hM₁B₀ x (hA₁_sub hxA₁)
        obtain ⟨e, heM₁, hex⟩ := hcov
        have hpos : 0 < (row M₁ x).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM₁, hex⟩⟩
        rw [row_sdiff_matching hM₁E x] at h1
        have hle := (row_bound hE x).1
        have hA₁_le := Finset.card_le_card hA₁_sub
        omega
  · -- B₀.card ≤ D₀.card ≤ B₀₁.card!
    -- Build M₁ ⊆ E covering ALL of B₀ and ALL of D₀, with left endpoints in B₀₁ and right endpoints in D₀!
    -- Wait: B₀ ⊆ B₀₁ and D₀ is complete to B₀₁ (by hD₀_comp!), so B₀ × D₀ ⊆ E and B₀₁ × D₀ ⊆ E!
    -- Just match B₀ into D₀, and match remaining D₀ into B₀₁ \ B₀ (possible since D₀.card ≤ B₀₁.card)!
    have hM1_ex : ∃ M₁ ⊆ E, isMatching M₁ ∧ (∀ x ∈ B₀, ∃ e ∈ M₁, e.1 = x) ∧
        (∀ y ∈ D₀, ∃ e ∈ M₁, e.2 = y) ∧ (∀ e ∈ M₁, e.1 ∈ B₀₁) ∧ (∀ e ∈ M₁, e.2 ∈ D₀) := by
      have hsub_B₀₁ : (E.filter fun e => e.1 ∈ B₀₁) ⊆ E := Finset.filter_subset _ _
      obtain ⟨M₁, hM₁f, hM₁m, hM₁B₀, hM₁D₀, hM₁inD₀⟩ :=
        matching_cover_AD_right (E.filter fun e => e.1 ∈ B₀₁) B₀ D₀
          (fun S hS => by
            by_cases hS0 : S.card = 0
            · omega
            · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
              have hsub : D₀ ⊆ S.biUnion (fun x' => D₀.filter fun y => (x', y) ∈ E.filter fun e => e.1 ∈ B₀₁) :=
                fun y hyD => Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hyD,
                  Finset.mem_filter.mpr ⟨hB₀_comp x (hS hxS) y (Finset.mem_filter.mp hyD).1, hB₀_sub (hS hxS)⟩⟩⟩
              exact ((Finset.card_le_card hS).trans (by omega : B₀.card ≤ D₀.card)).trans (Finset.card_le_card hsub))
          (fun y hy => by
            have hyY := (Finset.mem_filter.mp hy).1
            have hyd := (Finset.mem_filter.mp hy).2
            have hsub : B₀₁.image (fun x => (x, y)) ⊆ (E.filter fun e => e.1 ∈ B₀₁).filter (fun e => e.2 = y) := by
              intro e he; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD₀_comp y hyY hyd x hx, hx⟩, rfl⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hc
            exact hD₀_le_B₀₁.trans hc)
      exact ⟨M₁, hM₁f.trans hsub_B₀₁, hM₁m, hM₁B₀, hM₁D₀, fun e he => (Finset.mem_filter.mp (hM₁f he)).2, hM₁inD₀⟩
    obtain ⟨M₁, hM₁E, hM₁m, hM₁B₀, hM₁D₀, hM₁inB₀₁, hM₁inD₀⟩ := hM1_ex
    let E₁ := E \ M₁
    have hE₁L : ∀ x, (row E₁ x).card ≤ d - 1 := fun x =>
      row_card_sub_matching_le hM₁E x (d - 1) (by have := hdegL x; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E x).card by omega)
        have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).1
        by_cases hxB₀ : x ∈ B₀
        · exact hM₁B₀ x hxB₀
        · have := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hxB₀⟩); omega)
    have hE₁R : ∀ y, (col E₁ y).card ≤ d - 1 := fun y =>
      col_card_sub_matching_le hM₁E y (d - 1) (by have := hdegR y; omega) (fun h => by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E y).card by omega)
        have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).2
        exact hM₁D₀ y (Finset.mem_filter.mpr ⟨hyY, by omega⟩))
    let A₁ : Finset α := X.filter (fun x => (row E₁ x).card = d - 1)
    let D₁ : Finset β := Y.filter (fun y => (col E₁ y).card = d - 1)
    have hA₁_sub : A₁ ⊆ B₀ := by
      intro x hx
      obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
      by_contra hn
      have h1 := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩)
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.1 = x) (Finset.sdiff_subset : E₁ ⊆ E))
      change (row E₁ x).card ≤ (row E x).card at h2; omega
    have hD₀_sub_D₁ : D₀ ⊆ D₁ := by
      intro y hy
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyY, ?_⟩
      rw [col_sdiff_matching hM₁E y]
      have hle1 : (col M₁ y).card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => by
        by_contra hne
        exact hM₁m e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne
          (Or.inr ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
      obtain ⟨e, heM, hey⟩ := hM₁D₀ y hy
      have hpos : 0 < (col M₁ y).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hey⟩⟩
      omega
    have hAD1 : A₁.card ≤ D₁.card :=
      ((Finset.card_le_card hA₁_sub).trans (by omega : B₀.card ≤ D₀.card)).trans (Finset.card_le_card hD₀_sub_D₁)
    have hD₁_sub : D₁ ⊆ U_good := by
      intro y hy
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.mp hy
      have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
      change (col E₁ y).card ≤ (col E y).card at h2
      exact hD₀₁_sub y hyY (by omega)
    obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inUg⟩ :=
      extract_top_matching_exact X Y E M₁ hE hM₁E hM₁m A₁ D₁ U_good (d - 1) (by omega)
        (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun x hx => (Finset.mem_filter.mp hx).2)
        hAD1 hD₁_sub hUg_sub (by omega) hE₁L hE₁R (fun y hy => (Finset.mem_filter.mp hy).2)
        (fun ⟨y, hy⟩ => hUg2 ⟨y, (Finset.mem_filter.mp hy).1, by
          have h1 := (Finset.mem_filter.mp hy).2
          have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.2 = y) (Finset.sdiff_subset : E₁ ⊆ E))
          change (col E₁ y).card ≤ (col E y).card at h2; omega⟩)
    have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
    have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
    have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
    have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
    refine color_grid_bot_top E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
      (fun x => by
        rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
          have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
          exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
      (fun y => by
        rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
          have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
          exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
      defaultColor lists (fun e he => ?_)
    by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
    · by_cases h2 : ∀ f ∈ M₂, f.2 ≠ e.2
      · simp only [if_pos h1, if_pos h2]; have := hlist_all e he; omega
      · push Not at h2
        obtain ⟨f, hf, hfe⟩ := h2
        simp only [if_pos h1, if_neg (fun h : ∀ f ∈ M₂, f.2 ≠ e.2 => h f hf hfe), add_zero]
        have := hlist_good e he (hfe ▸ hM₂inUg f hf); omega
    · push Not at h1
      obtain ⟨f, hf, hfe⟩ := h1
      by_cases h2 : ∀ f' ∈ M₂, f'.2 ≠ e.2
      · simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), if_pos h2, add_zero]
        have := hlist_B01 e he (hfe ▸ hM₁inB₀₁ f hf); omega
      · push Not at h2
        obtain ⟨f', hf', hfe'⟩ := h2
        simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe),
          if_neg (fun h : ∀ f' ∈ M₂, f'.2 ≠ e.2 => h f' hf' hfe'), add_zero]
        exact hlist_B01_good e he (hfe ▸ hM₁inB₀₁ f hf) (hfe' ▸ hM₂inUg f' hf')

end E19PairwiseBCollision

/-! Part 3A: Linear-space setup, assembly bridge, grid helpers, and reserved matching lemmas. -/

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

/-- Unconditional Chang-Lawler `(3u/2)`-coloring of `LU(B)` for `D_b ≤ 2`, `7 ≤ u ≤ b`. -/
private theorem exists_d_chang_lawler {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ LU_of L B, ∀ c ∈ LU_of L B, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) := by
  have hUn := card_U_add_card_B B
  let q := (3 * (U_of B).card) / 2
  obtain ⟨cU, hcU⟩ := E19ChangLawler.color_LU_chang_lawler
    (db := 1) (q := q) L B hB hlin (fun x hx => by change (T_of (LU_of L B) x).card ≤ 1 + 1; have := hdb x hx; omega)
    (by change 2 ≤ (U_of B).card; omega)
    (by change 3 * (((U_of B).card - 3) / 2) + min 1 (((U_of B).card - 3) / 3) + 1 ≤ q
        dsimp only [q]; omega)
    (by change 3 * (U_of B).card - 5 + 3 * min 1 (((U_of B).card - 2) / 2) < 2 * q
        dsimp only [q]; omega)
  have hq : q ≤ n - 1 := by dsimp only [q]; omega
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨fun a => if h : a ∈ LU_of L B then ⟨(cU ⟨a, h⟩).val, (cU ⟨a, h⟩).isLt.trans_le hq⟩ else z0, ?_⟩
  intro a ha c hc hne hmeet heq
  simp only [dif_pos ha, dif_pos hc] at heq
  have hv : (cU ⟨a, ha⟩).val = (cU ⟨c, hc⟩).val := congrArg (fun t : Fin (n - 1) => t.val) heq
  exact hcU ⟨a, ha⟩ ⟨c, hc⟩ (fun h => hne (congrArg Subtype.val h)) hmeet (Fin.ext hv)

/-- Grid coloring when max degree on BOTH sides is `≤ d - 1`, high-degree left vertices are in `B₁`,
high-degree right vertices are in `U_good`, and list sizes are `d` on `B₁ × U_good`, `d - 1` on `B₁ ∪ U_good`, `d - 2` everywhere. -/
private theorem color_grid_deg_d_sub_1 {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (E : Finset (α × β)) (d : ℕ) (hd : 4 ≤ d)
    (hdegL : ∀ x, (row E x).card ≤ d - 1) (hdegR : ∀ y, (col E y).card ≤ d - 1)
    (B₁ : Finset α) (U_good : Finset β)
    (hA₁ : ∀ x, (row E x).card = d - 1 → x ∈ B₁)
    (hD₁ : ∀ y, (col E y).card = d - 1 → y ∈ U_good)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hlist_both : ∀ e ∈ E, e.1 ∈ B₁ → e.2 ∈ U_good → d ≤ (lists e).card)
    (hlist_left : ∀ e ∈ E, e.1 ∈ B₁ → d - 1 ≤ (lists e).card)
    (hlist_right : ∀ e ∈ E, e.2 ∈ U_good → d - 1 ≤ (lists e).card)
    (hlist_all : ∀ e ∈ E, d - 2 ≤ (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  obtain ⟨c0, hc0L, hc0R⟩ := E19AsympBlock.bipartite_edge_coloring E (d - 1) hdegL hdegR
  let z0 : Fin (d - 1) := ⟨0, by omega⟩
  let M0 : Finset (α × β) := (E.attach.filter (fun e => c0 e = z0)).image Subtype.val
  have hM0E : M0 ⊆ E := fun e he => by obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; exact e'.2
  have hM0m : isMatching M0 := by
    intro e₁ h₁ e₂ h₂ hne hadj
    obtain ⟨e₁', h₁', rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨e₂', h₂', rfl⟩ := Finset.mem_image.mp h₂
    have hne' : e₁' ≠ e₂' := fun h => hne (congrArg Subtype.val h)
    have hceq : c0 e₁' = c0 e₂' := (Finset.mem_filter.mp h₁').2.trans (Finset.mem_filter.mp h₂').2.symm
    rcases hadj with h | h
    · exact hc0L e₁' e₂' hne' h hceq
    · exact hc0R e₁' e₂' hne' h hceq
  let M₁ := M0.filter (fun e => e.1 ∈ B₁)
  let M₂ := M0.filter (fun e => e.1 ∉ B₁ ∧ e.2 ∈ U_good)
  have hM₁E : M₁ ⊆ E := (Finset.filter_subset _ _).trans hM0E
  have hM₂E : M₂ ⊆ E := (Finset.filter_subset _ _).trans hM0E
  have hM₁m : isMatching M₁ := fun e₁ h₁ e₂ h₂ => hM0m e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1
  have hM₂m : isMatching M₂ := fun e₁ h₁ e₂ h₂ => hM0m e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1
  have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 =>
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hM_covL : ∀ x, (row E x).card = d - 1 → ∃ e ∈ M₁ ∪ M₂, e.1 = x := by
    intro x hxd
    have hxB : x ∈ B₁ := hA₁ x hxd
    have hinj : Set.InjOn (fun e : E => c0 e) ((E.attach.filter fun e => e.1.1 = x) : Set E) := by
      intro e₁ h₁ e₂ h₂ heq; by_contra hne
      exact hc0L e₁ e₂ hne ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
    have hcard_f : (E.attach.filter fun e => e.1.1 = x).card = d - 1 := by
      have heq : (E.attach.filter fun e => e.1.1 = x).image Subtype.val = row E x := by
        ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, row]
        constructor
        · rintro ⟨e', h1, rfl⟩; exact ⟨e'.2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩
      rw [← hxd, ← heq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hsurj : (E.attach.filter fun e => e.1.1 = x).image c0 = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injOn hinj, hcard_f, Finset.card_univ, Fintype.card_fin])
    obtain ⟨e', he', hc'⟩ := Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_univ z0)
    have heM0 : e'.1 ∈ M0 := Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc'⟩, rfl⟩
    have hex : e'.1.1 = x := (Finset.mem_filter.mp he').2
    exact ⟨e'.1, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM0, hex ▸ hxB⟩), hex⟩
  have hM_covR : ∀ y, (col E y).card = d - 1 → ∃ e ∈ M₁ ∪ M₂, e.2 = y := by
    intro y hyd
    have hyU : y ∈ U_good := hD₁ y hyd
    have hinj : Set.InjOn (fun e : E => c0 e) ((E.attach.filter fun e => e.1.2 = y) : Set E) := by
      intro e₁ h₁ e₂ h₂ heq; by_contra hne
      exact hc0R e₁ e₂ hne ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
    have hcard_f : (E.attach.filter fun e => e.1.2 = y).card = d - 1 := by
      have heq : (E.attach.filter fun e => e.1.2 = y).image Subtype.val = col E y := by
        ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, col]
        constructor
        · rintro ⟨e', h1, rfl⟩; exact ⟨e'.2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩
      rw [← hyd, ← heq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hsurj : (E.attach.filter fun e => e.1.2 = y).image c0 = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injOn hinj, hcard_f, Finset.card_univ, Fintype.card_fin])
    obtain ⟨e', he', hc'⟩ := Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_univ z0)
    have heM0 : e'.1 ∈ M0 := Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc'⟩, rfl⟩
    have hey : e'.1.2 = y := (Finset.mem_filter.mp he').2
    by_cases h1 : e'.1.1 ∈ B₁
    · exact ⟨e'.1, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM0, h1⟩), hey⟩
    · exact ⟨e'.1, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM0, h1, hey ▸ hyU⟩), hey⟩
  refine color_grid_bot_top E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
    (fun x => row_card_sub_matching_le (Finset.union_subset hM₁E hM₂E) x (d - 2) (by have := hdegL x; omega)
      (fun h => hM_covL x (by omega)))
    (fun y => col_card_sub_matching_le (Finset.union_subset hM₁E hM₂E) y (d - 2) (by have := hdegR y; omega)
      (fun h => hM_covR y (by omega)))
    defaultColor lists (fun e he => ?_)
  by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
  · by_cases h2 : ∀ f ∈ M₂, f.2 ≠ e.2
    · simp only [if_pos h1, if_pos h2]; have := hlist_all e he; omega
    · push Not at h2
      obtain ⟨f, hf, hfe⟩ := h2
      simp only [if_pos h1, if_neg (fun h : ∀ f ∈ M₂, f.2 ≠ e.2 => h f hf hfe), add_zero]
      have := hlist_right e he (hfe ▸ (Finset.mem_filter.mp hf).2.2); omega
  · push Not at h1
    obtain ⟨f, hf, hfe⟩ := h1
    by_cases h2 : ∀ f' ∈ M₂, f'.2 ≠ e.2
    · simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), if_pos h2, add_zero]
      have := hlist_left e he (hfe ▸ (Finset.mem_filter.mp hf).2); omega
    · push Not at h2
      obtain ⟨f', hf', hfe'⟩ := h2
      simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe),
        if_neg (fun h : ∀ f' ∈ M₂, f'.2 ≠ e.2 => h f' hf' hfe'), add_zero]
      exact hlist_both e he (hfe ▸ (Finset.mem_filter.mp hf).2) (hfe' ▸ (Finset.mem_filter.mp hf').2.2)

set_option maxHeartbeats 800000 in
/-- Grid coloring for the odd-`u` Case 2 of Theorem 2 (`M₁` on `B₀` covers `A₀` and `D₀ ∪ {z*}`). -/
private theorem color_grid_case2 {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (X : Finset α) (Y : Finset β) (E : Finset (α × β)) (d : ℕ) (hd : 4 ≤ d)
    (hE : E ⊆ X ×ˢ Y) (hYd : Y.card ≤ d)
    (B₀ : Finset α) (hB₀_sub : B₀ ⊆ X) (hB₀_lt : B₀.card + 1 ≤ d)
    (hB₀_comp : ∀ x ∈ B₀, ∀ y ∈ Y, (x, y) ∈ E)
    (hrestL : ∀ x ∈ X \ B₀, (row E x).card ≤ d - 2)
    (hdegR : ∀ y, (col E y).card ≤ d)
    (z_star : β) (hz_Y : z_star ∈ Y) (hz_deg : (col E z_star).card = d - 1)
    (hD0z_le_B0 : (Y.filter (fun y => (col E y).card = d)).card + 1 ≤ B₀.card)
    (hY_ge3 : 3 ≤ Y.card)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hlist_B0 : ∀ e ∈ E, e.1 ∈ B₀ → d ≤ (lists e).card)
    (hlist_good : ∀ e ∈ E, e.2 ≠ z_star → d - 1 ≤ (lists e).card)
    (hlist_all : ∀ e ∈ E, d - 2 ≤ (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let D₀ : Finset β := Y.filter (fun y => (col E y).card = d)
  let D₀z : Finset β := insert z_star D₀
  let A₀ : Finset α := X.filter (fun x => (row E x).card = d)
  have hdegL : ∀ x, (row E x).card ≤ d := fun x => (row_bound hE x).1.trans hYd
  have hz_not_D0 : z_star ∉ D₀ := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hD₀z_card : D₀z.card = D₀.card + 1 := Finset.card_insert_of_notMem hz_not_D0
  have hD₀z_sub : D₀z ⊆ Y := Finset.insert_subset hz_Y (Finset.filter_subset _ _)
  have hA₀_sub : A₀ ⊆ B₀ := by
    intro x hx; obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
    by_contra hn; have := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩); omega
  -- Build M₁ ⊆ E with e.1 ∈ B₀ covering A₀ and D₀z!
  have hD₀z_le_B₀ : D₀z.card ≤ B₀.card := by
    have : D₀.card + 1 ≤ B₀.card := hD0z_le_B0; omega
  have hM₁_ex : ∃ M₁ ⊆ E, isMatching M₁ ∧ (∀ x ∈ A₀, ∃ e ∈ M₁, e.1 = x) ∧
      (∀ y ∈ D₀z, ∃ e ∈ M₁, e.2 = y) ∧ (∀ e ∈ M₁, e.1 ∈ B₀) := by
    by_cases hA0_empty : A₀ = ∅
    · -- Match D₀z injectively into B₀!
      have hhall : ∀ S ⊆ D₀z, S.card ≤ (S.biUnion (fun y => B₀.filter fun x => (x, y) ∈ E)).card := by
        intro S hS
        by_cases hS0 : S.card = 0
        · omega
        · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
          have hsub : B₀ ⊆ S.biUnion (fun y' => B₀.filter fun x => (x, y') ∈ E) := fun x hx =>
            Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hx, hB₀_comp x hx y (hD₀z_sub (hS hyS))⟩⟩
          exact ((Finset.card_le_card hS).trans hD₀z_le_B₀).trans (Finset.card_le_card hsub)
      obtain ⟨f, hf_in, hf_inj⟩ := hall_inj D₀z (fun y => B₀.filter fun x => (x, y) ∈ E) hhall
      obtain ⟨M₁, hM₁E, hM₁m, hM₁D, _, hM₁L⟩ :=
        matching_of_inj_right E D₀z f (fun y => (Finset.mem_filter.mp (hf_in y)).2) hf_inj
      refine ⟨M₁, hM₁E, hM₁m, by simp [hA0_empty], hM₁D, fun e he => ?_⟩
      obtain ⟨y, hy⟩ := (hM₁L e.1).mp ⟨e, he, rfl⟩
      rw [← hy]; exact (Finset.mem_filter.mp (hf_in y)).1
    · -- A₀ ≠ ∅ ⇒ Y.card = d, so A₀ = B₀, B₀.card < d = Y.card!
      have hY_eq_d : Y.card = d := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA0_empty
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := (row_bound hE x).1; omega
      have hhall : ∀ S ⊆ D₀z, S.card ≤ (S.biUnion (fun y => B₀.filter fun x => (x, y) ∈ E)).card := by
        intro S hS
        by_cases hS0 : S.card = 0
        · omega
        · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
          have hsub : B₀ ⊆ S.biUnion (fun y' => B₀.filter fun x => (x, y') ∈ E) := fun x hx =>
            Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hx, hB₀_comp x hx y (hD₀z_sub (hS hyS))⟩⟩
          exact ((Finset.card_le_card hS).trans hD₀z_le_B₀).trans (Finset.card_le_card hsub)
      obtain ⟨M₁, hM₁E, hM₁m, hM₁B₀, hM₁D, hM₁inB₀⟩ :=
        matching_cover_AD_left E B₀ D₀z hhall (fun x hx => by
          change B₀.card ≤ (row E x).card
          have hsub : Y.image (fun y => (x, y)) ⊆ row E x := by
            intro e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
            exact Finset.mem_filter.mpr ⟨hB₀_comp x hx y hy, rfl⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hc
          omega)
      exact ⟨M₁, hM₁E, hM₁m, fun x hx => hM₁B₀ x (hA₀_sub hx), hM₁D, hM₁inB₀⟩
  obtain ⟨M₁, hM₁E, hM₁m, hM₁A₀, hM₁D₀z, hM₁inB₀⟩ := hM₁_ex
  let E₁ := E \ M₁
  have hE₁L : ∀ x, (row E₁ x).card ≤ d - 1 := fun x =>
    row_card_sub_matching_le hM₁E x (d - 1) (by have := hdegL x; omega) (fun h => by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E x).card by omega)
      have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).1
      exact hM₁A₀ x (Finset.mem_filter.mpr ⟨hxX, by omega⟩))
  have hE₁R : ∀ y, (col E₁ y).card ≤ d - 1 := fun y =>
    col_card_sub_matching_le hM₁E y (d - 1) (by have := hdegR y; omega) (fun h => by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E y).card by omega)
      have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.mem_filter.mp he).1)).2
      exact hM₁D₀z y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
  have hz_deg1 : (col E₁ z_star).card ≤ d - 2 := by
    rw [col_sdiff_matching hM₁E z_star]
    obtain ⟨e, heM, hez⟩ := hM₁D₀z z_star (Finset.mem_insert_self z_star D₀)
    have hpos : 0 < (col M₁ z_star).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hez⟩⟩
    omega
  let U_good : Finset β := Y.erase z_star
  let A₁ : Finset α := X.filter (fun x => (row E₁ x).card = d - 1)
  let D₁ : Finset β := Y.filter (fun y => (col E₁ y).card = d - 1)
  have hA₁_sub : A₁ ⊆ B₀ := by
    intro x hx; obtain ⟨hxX, hxd⟩ := Finset.mem_filter.mp hx
    by_contra hn
    have h1 := hrestL x (Finset.mem_sdiff.mpr ⟨hxX, hn⟩)
    have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : α × β => e.1 = x) (Finset.sdiff_subset : E₁ ⊆ E))
    change (row E₁ x).card ≤ (row E x).card at h2; omega
  have hD₁_sub : D₁ ⊆ U_good := by
    intro y hy; obtain ⟨hyY, hyd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨fun heq => by rw [heq] at hyd; omega, hyY⟩
  have hUg2 : 2 ≤ U_good.card := by rw [Finset.card_erase_of_mem hz_Y]; omega
  by_cases hAD1 : A₁.card ≤ D₁.card
  · obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inUg⟩ :=
      extract_top_matching_exact X Y E M₁ hE hM₁E hM₁m A₁ D₁ U_good (d - 1) (by omega)
        (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun x hx => (Finset.mem_filter.mp hx).2)
        hAD1 hD₁_sub (Finset.erase_subset _ _) (by omega) hE₁L hE₁R
        (fun y hy => (Finset.mem_filter.mp hy).2) (fun _ => hUg2)
    have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
    have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
    have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
    have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
    refine color_grid_bot_top E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
      (fun x => by
        rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
          have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
          exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
      (fun y => by
        rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
          have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
          exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
      defaultColor lists (fun e he => ?_)
    by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
    · by_cases h2 : ∀ f ∈ M₂, f.2 ≠ e.2
      · simp only [if_pos h1, if_pos h2]; have := hlist_all e he; omega
      · push Not at h2
        obtain ⟨f, hf, hfe⟩ := h2
        simp only [if_pos h1, if_neg (fun h : ∀ f ∈ M₂, f.2 ≠ e.2 => h f hf hfe), add_zero]
        have := hlist_good e he (hfe ▸ (Finset.mem_erase.mp (hM₂inUg f hf)).1); omega
    · push Not at h1
      obtain ⟨f, hf, hfe⟩ := h1
      simp only [if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
      have := hlist_B0 e he (hfe ▸ hM₁inB₀ f hf); omega
  · have hA₁_lt_Y : A₁.card + 1 ≤ Y.card := by
      -- Since A₁ ≠ ∅, every x ∈ A₁ has deg_{E₁}(x) = d - 1 ≤ Y.card, so Y.card ∈ {d - 1, d}.
      -- If Y.card = d: A₁ ⊆ B₀ has A₁.card ≤ B₀.card ≤ d - 1 < Y.card.
      -- If Y.card = d - 1: the vertex x₀ ∈ B₀ matched to z_star in M₁ has deg_{E₁}(x₀) = Y.card - 1 = d - 2,
      -- so x₀ ∉ A₁, hence A₁ ⊆ B₀.erase x₀, wait: could B₀.card = d - 1 = Y.card? Then A₁.card ≤ B₀.card - 1 < Y.card!
      obtain ⟨x, hxA₁⟩ := Finset.card_pos.mp (show 0 < A₁.card by omega)
      have hxd1 := (Finset.mem_filter.mp hxA₁).2
      have hleY : (row E₁ x).card ≤ Y.card := (row_bound (Finset.sdiff_subset.trans hE) x).1
      by_cases hYd_eq : Y.card = d
      · have := Finset.card_le_card hA₁_sub; omega
      · have hY_eq : Y.card = d - 1 := by omega
        obtain ⟨e₀, he₀M, _⟩ := hM₁D₀z z_star (Finset.mem_insert_self z_star D₀)
        have hx₀_not : e₀.1 ∉ A₁ := by
          intro hmem
          have h1 := (Finset.mem_filter.mp hmem).2
          rw [row_sdiff_matching hM₁E e₀.1] at h1
          have hpos : 0 < (row M₁ e₀.1).card := Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀M, rfl⟩⟩
          have hle := (row_bound hE e₀.1).1
          omega
        have hsub : A₁ ⊆ B₀.erase e₀.1 := fun w hw => Finset.mem_erase.mpr ⟨fun heq => hx₀_not (heq ▸ hw), hA₁_sub hw⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hM₁inB₀ e₀ he₀M)] at hc
        omega
    obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂D, hM₂inA⟩ :=
      extract_bot_matching_after_one X Y E M₁ hE hM₁E hM₁m A₁ D₁
        (fun x hx => hB₀_comp x (hA₁_sub hx)) (fun y hy => (Finset.mem_filter.mp hy).1)
        (by omega) hA₁_lt_Y
    have hM₂E₁' : M₂ ⊆ E₁ := hM₂E₁
    have hM₂E : M₂ ⊆ E := hM₂E₁.trans Finset.sdiff_subset
    have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
    have hsdiff_eq : E \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
    refine color_grid_two_bot E M₁ M₂ d (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
      (fun x => by
        rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁' x (d - 2) (by have := hE₁L x; omega) (fun h => by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
          have hxX : x ∈ X := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
          exact hM₂A x (Finset.mem_filter.mpr ⟨hxX, by omega⟩)))
      (fun y => by
        rw [hsdiff_eq]; refine col_card_sub_matching_le hM₂E₁' y (d - 2) (by have := hE₁R y; omega) (fun h => by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E₁ y).card by omega)
          have hyY : y ∈ Y := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hE (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).2
          exact hM₂D y (Finset.mem_filter.mpr ⟨hyY, by omega⟩)))
      defaultColor lists (fun e he => ?_)
    by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
    · by_cases h2 : ∀ f ∈ M₂, f.1 ≠ e.1
      · simp only [if_pos (And.intro h1 h2)]; have := hlist_all e he; omega
      · push Not at h2
        obtain ⟨f, hf, hfe⟩ := h2
        simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.2 f hf hfe), if_pos h1]
        have := hlist_B0 e he (hA₁_sub (hfe ▸ hM₂inA f hf)); omega
    · push Not at h1
      obtain ⟨f, hf, hfe⟩ := h1
      simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.1 f hf hfe),
        if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
      exact hlist_B0 e he (hfe ▸ hM₁inB₀ f hf)

/-! ### Simple graph matchings on `H₂` -/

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

set_option maxHeartbeats 1600000 in
/-- Unified reserved-matching theorem for `R2.H2` (`7 ≤ u`, `∃ x ∈ B, 2 ≤ deg_F(x)`):
Let `S_all = {y ∈ U : (hitB y = 0 ∧ |T(y)| ≥ u - 2) ∨ (hitB y = 1 ∧ |T(y)| = u - 1)}`.
Then EITHER:
(1) `∃ M ⊆ LU(B)` pairwise disjoint, disjoint from `B`, covering ALL of `S_all`, OR
(2) `U = C0 ∪ D1`, `|D1| ≥ 4`, `|B0| ≥ |D0| + 2`, and `∃ z* ∈ D1, ∃ M ⊆ H2` pairwise disjoint covering `U \ {z*}`! -/
private theorem exists_reserved_matching {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card) :
    let U := U_of B
    let F := LU_of L B
    let S_all := U.filter (fun y =>
      (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
      (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1))
    (∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧ S_all ⊆ Vcov M) ∨
    (∃ z_star ∈ U, hitB_of F B z_star = 1 ∧ (D0_of F B).card + 2 ≤ (B0_of F B).card ∧
      ∃ M ⊆ H2_of L B, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ a ∈ M, Disjoint a B) ∧ U.erase z_star ⊆ Vcov M) := by
  intro U F S_all
  let H2 := H2_of L B
  have hH2_sub_F : H2 ⊆ F := Finset.filter_subset _ _
  have hH2_props : ∀ e ∈ H2, e.card = 2 ∧ e ⊆ U := by
    intro e he
    have hc2 := (Finset.mem_filter.mp he).2
    have hdisj := pair_mem_H2_disjoint he
    exact ⟨hc2, fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp hdisj hw)⟩
  -- Helper: non-neighbors of y ∈ S_all in H2 inside U \ {y}
  have hH2_nonnb_D1 : ∀ y ∈ U, hitB_of F B y = 1 → (T_of F y).card = U.card - 1 →
      ∃ a ∈ Fhit_of F B, y ∈ a ∧ (a ∩ U).card = 2 ∧
        ∀ w ∈ U, w ≠ y → w ∉ a → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < hitB_of F B y by omega)
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have ha2 : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT a (Finset.mem_filter.mpr ⟨haF, hya⟩)
    refine ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩, hya, ha2, fun w hwU hwy hwa => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c hcT
    have hca : c ≠ a := fun h => hwa (h ▸ hwc)
    have hc_disjB : Disjoint c B := by
      refine Finset.disjoint_left.mpr fun x hxc hxB => ?_
      have hc_in : c ∈ F.filter (fun e => y ∈ e ∧ (e ∩ B).Nonempty) :=
        Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩
      exact hca (Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _ hc_in _ ha)
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_C0 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 1 →
      ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT w hwU hwy
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_D0_3 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 2 →
      ∃ t ∈ F, y ∈ t ∧ t.card = 3 ∧ Disjoint t B ∧
        ∀ w ∈ U, w ≠ y → w ∉ t → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨t, htT, ht3U, htrest⟩ := T_card_eq_u_sub_two_structure hlin hcov hyU (by omega) hyT
    obtain ⟨htF, hyt⟩ := Finset.mem_filter.mp htT
    have ht_disjB : Disjoint t B := Finset.disjoint_left.mpr fun x hxt hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hyt, ⟨x, Finset.mem_inter.mpr ⟨hxt, hxB⟩⟩⟩⟩
      omega
    have htcard : t.card = 3 := by
      have hadd : (t ∩ B).card + (t ∩ U).card = t.card := block_inter_B_add_inter_U B t
      have ht3U' : (t ∩ U).card = 3 := ht3U
      have h0 : (t ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ht_disjB)
      omega
    refine ⟨t, htF, hyt, htcard, ht_disjB, fun w hwU hwy hwt => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hct : c ≠ t := fun h => hwt (h ▸ hwc)
    have hc2U : (c ∩ U).card = 2 := htrest c hcT hct
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  -- Every y ∈ S_all has at most 2 non-neighbors in U \ {y}!
  have hnonnb_le2 : ∀ y ∈ S_all, ((U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 := by
    intro y hyS
    obtain ⟨hyU, hcase⟩ := Finset.mem_filter.mp hyS
    have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
    · by_cases hTeq : (T_of F y).card = U.card - 1
      · have h0 : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w hw => by
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            exact not_not.mpr (hH2_nonnb_C0 y hyU hy0 hTeq w hwU hwy)
        rw [h0, Finset.card_empty]; omega
      · have hT2 : (T_of F y).card = U.card - 2 := by omega
        obtain ⟨t, _, hyt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 y hyU hy0 hT2
        have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ t.erase y := by
          intro w hw
          obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
          refine Finset.mem_erase.mpr ⟨hwy, ?_⟩
          by_contra hwt; exact hnotH (htmiss w hwU hwy hwt)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hyt, ht3])
    · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
      have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase y := by
        intro w hw
        obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
        refine Finset.mem_erase.mpr ⟨hwy, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
        by_contra hwa; exact hnotH (hamiss w hwU hwy hwa)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hyU⟩), ha2U]; omega)
  have hdegH2_ge : ∀ y ∈ S_all, U.card - 3 ≤ (U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2)).card := by
    intro y hyS
    have hyU := (Finset.mem_filter.mp hyS).1
    have hpart := Finset.card_filter_add_card_filter_not (s := U.erase y) (fun w => ({y, w} : Finset (Fin n)) ∈ H2)
    have h1 := hnonnb_le2 y hyS
    have heq : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∈ H2) =
        U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_of_mem hyU] at hpart
    omega
  -- Take M ⊆ H2 maximizing (n + 1) * |M| + |Vcov M ∩ S_all|
  let cands : Finset (Finset (Finset (Fin n))) :=
    H2.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S_all).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H2 := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ U := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv; exact (hH2_props e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2_props e (hMH he)).1)
  by_cases hcov_all : S_all ⊆ Vcov M
  · exact Or.inl ⟨M, hMH.trans hH2_sub_F, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), hcov_all⟩
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S_all, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hcov_all hall
  have hzU : z ∈ U := (Finset.mem_filter.mp hzS).1
  -- Helper: any H2-edge between two vertices outside Vcov M contradicts maximality!
  have hno_unc_edge : ∀ a b : Fin n, a ∉ Vcov M → b ∉ Vcov M → ({a, b} : Finset (Fin n)) ∉ H2 := by
    intro a b haM hbM hab
    let M' := insert ({a, b} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hab hMH), matching_insert_pair hMpd haM hbM⟩
    have hnot_in : ({a, b} : Finset (Fin n)) ∉ M := fun h => haM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no augmenting 3-edge path a — u — v — b with a ≠ b outside Vcov M and {u, v} ∈ M!
  have hno_aug : ∀ a b u v : Fin n, a ≠ b → a ∉ Vcov M → b ∉ Vcov M →
      ({u, v} : Finset (Fin n)) ∈ M → ({a, u} : Finset (Fin n)) ∈ H2 → ({b, v} : Finset (Fin n)) ∈ H2 → False := by
    intro a b u v hab haM hbM huv hau hbv
    have huv_ne : u ≠ v := by
      have hc := (hH2_props {u, v} (hMH huv)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hnotV : ∀ w : Fin n, w = a ∨ w = b ∨ w = u ∨ w = v → w ∉ Vcov (M.erase {u, v}) := by
      intro w hw hwin
      obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      rcases hw with hwa | hwb | hwu | hwv
      · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hwa ▸ hwf⟩)
      · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hwb ▸ hwf⟩)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_self u {v}) (hwu ▸ hwf)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (hwv ▸ hwf)
    let M1 := insert ({a, u} : Finset (Fin n)) (M.erase {u, v})
    have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV u (Or.inr (Or.inr (Or.inl rfl))))
    have hub : u ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_self u {v}⟩)
    have hva : v ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
    have hb_not1 : b ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
        rcases hbf with rfl | rfl; exact hab rfl; exact hub rfl
      · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
    have hv_not1 : v ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
        rcases hvf with rfl | rfl; exact hva rfl; exact huv_ne rfl
      · exact hnotV v (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hvf⟩)
    let M2 := insert ({b, v} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbv (Finset.insert_subset hau ((Finset.erase_subset _ _).trans hMH))),
       matching_insert_pair hM1pd hb_not1 hv_not1⟩
    have h1not : ({a, u} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
      hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({b, v} : Finset (Fin n)) ∉ M1 := fun h =>
      hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M2 hM2c
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, huv⟩
    have hc2 : M2.card = M.card + 1 := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem huv]; omega
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc2, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no 1-edge swap replacing {v, v'} ∈ M (with v ∉ S_all) by {z, v'}!
  have hno_swap1 : ∀ v v' : Fin n, ({v, v'} : Finset (Fin n)) ∈ M → v ∉ S_all → ({z, v'} : Finset (Fin n)) ∉ H2 := by
    intro v v' hvv' hvS hzv'
    have hMe_pd : ((M.erase {v, v'} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hz_not : z ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
      exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
    have hv'_not : v' ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      exact Finset.disjoint_left.mp (hMpd hvv' hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) hvf
    let M' := insert ({z, v'} : Finset (Fin n)) (M.erase {v, v'})
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzv' ((Finset.erase_subset _ _).trans hMH)),
       matching_insert_pair hMe_pd hz_not hv'_not⟩
    have hnot_in : ({z, v'} : Finset (Fin n)) ∉ M.erase {v, v'} := fun h =>
      hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{v, v'}, hvv'⟩
    have hc1 : M'.card = M.card := by
      rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem hvv']; omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M' ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
        by_cases hfe : f = {v, v'}
        · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩, hwv' ▸ hwS⟩
        · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M' hM'c
    dsimp only [score] at hle; rw [hc1] at hle; omega
  -- Helper: no 2-edge swap replacing {v, v'} ∈ M (v ∉ S_all) and {a₁, a₂} ∈ M by {v', a₁} and {z, a₂}!
  have hno_swap2 : ∀ v v' a₁ a₂ : Fin n,
      ({v, v'} : Finset (Fin n)) ∈ M → ({a₁, a₂} : Finset (Fin n)) ∈ M →
      ({v, v'} : Finset (Fin n)) ≠ {a₁, a₂} → v ∉ S_all →
      ({v', a₁} : Finset (Fin n)) ∈ H2 → ({z, a₂} : Finset (Fin n)) ∈ H2 → False := by
    intro v v' a₁ a₂ he hf hef hvS hv'a1 hza2
    have hdisj_ef : Disjoint ({v, v'} : Finset (Fin n)) {a₁, a₂} := hMpd he hf hef
    have ha12 : a₁ ≠ a₂ := by
      have hc := (hH2_props {a₁, a₂} (hMH hf)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    let M0 := (M.erase {v, v'}).erase {a₁, a₂}
    have hM0_sub : M0 ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hM0_pd : (M0 : Set (Finset (Fin n))).PairwiseDisjoint id := hMpd.subset hM0_sub
    have hnot0 : ∀ w : Fin n, w = z ∨ w = v' ∨ w = a₁ ∨ w = a₂ → w ∉ Vcov M0 := by
      intro w hw hwin
      obtain ⟨g, hg, hwg⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hgf, hg1⟩ := Finset.mem_erase.mp hg
      obtain ⟨hge, hgM⟩ := Finset.mem_erase.mp hg1
      rcases hw with hwz | hwv' | hwa1 | hwa2
      · exact hzM (mem_Vcov_iff.mpr ⟨g, hgM, hwz ▸ hwg⟩)
      · exact Finset.disjoint_left.mp (hMpd he hgM hge.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_self a₁ {a₂}) (hwa1 ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)) (hwa2 ▸ hwg)
    let M1 := insert ({v', a₁} : Finset (Fin n)) M0
    have hM1_pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hM0_pd (hnot0 v' (Or.inr (Or.inl rfl))) (hnot0 a₁ (Or.inr (Or.inr (Or.inl rfl))))
    have hzv' : z ≠ v' := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, he, h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
    have hza1 : z ≠ a₁ := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hf, h.symm ▸ Finset.mem_insert_self a₁ {a₂}⟩)
    have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp hdisj_ef (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    have hz_not1 : z ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, hzg⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
        rcases hzg with h1 | h2; exact hzv' h1; exact hza1 h2
      · exact hnot0 z (Or.inl rfl) (mem_Vcov_iff.mpr ⟨g, hg0, hzg⟩)
    have ha2_not1 : a₂ ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, ha2g⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha2g
        rcases ha2g with h1 | h2; exact ha2v' h1; exact ha12 h2.symm
      · exact hnot0 a₂ (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨g, hg0, ha2g⟩)
    let M2 := insert ({z, a₂} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hza2 (Finset.insert_subset hv'a1 (hM0_sub.trans hMH))),
       matching_insert_pair hM1_pd hz_not1 ha2_not1⟩
    have h1not : ({v', a₁} : Finset (Fin n)) ∉ M0 := fun h =>
      hnot0 v' (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({z, a₂} : Finset (Fin n)) ∉ M1 := fun h =>
      hz_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hf_in_er : ({a₁, a₂} : Finset (Fin n)) ∈ M.erase {v, v'} := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
    have hc2 : M2.card = M.card := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not,
        Finset.card_erase_of_mem hf_in_er, Finset.card_erase_of_mem he]
      have hMge2 : 2 ≤ M.card := by
        have hsub : ({({v, v'} : Finset (Fin n)), {a₁, a₂}} : Finset (Finset (Fin n))) ⊆ M := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl; exact he; exact hf
        exact (by rw [Finset.card_pair hef] : 2 = _).trans_le (Finset.card_le_card hsub)
      omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M2 ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨g, hgM, hwg⟩ := mem_Vcov_iff.mp hwM
        by_cases hge : g = {v, v'}
        · rw [hge] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
          rcases hwg with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_self _ _⟩, hwv' ▸ hwS⟩
        · by_cases hgf : g = {a₁, a₂}
          · rw [hgf] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
            rcases hwg with hwa1 | hwa2
            · rw [hwa1]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)⟩, hwa1 ▸ hwS⟩
            · rw [hwa2]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩, hwa2 ▸ hwS⟩
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨g,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge, hgM⟩⟩)), hwg⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M2 hM2c
    dsimp only [score] at hle; rw [hc2] at hle; omega
  -- Size lower bound: every H2-neighbor of z lies in Vcov M, so |Vcov M| ≥ u - 3 ≥ 4, |M| ≥ 2!
  have hNz_sub_Vcov : U.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H2) ⊆ Vcov M := by
    intro w hw
    by_contra hwM
    exact hno_unc_edge z w hzM hwM (Finset.mem_filter.mp hw).2.2
  have hVcov_ge : U.card - 3 ≤ (Vcov M).card := (hdegH2_ge z hzS).trans (Finset.card_le_card hNz_sub_Vcov)
  have hu7' : 7 ≤ U.card := hu7
  have hM_ge2 : 2 ≤ M.card := by omega
  -- CLAIM 1: z is the UNIQUE vertex of S_all outside Vcov M!
  have hS_unique : ∀ w ∈ S_all, w ≠ z → w ∈ Vcov M := by
    intro w hwS hwz
    by_contra hwM
    have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
    have hzw_not : ({z, w} : Finset (Fin n)) ∉ H2 := hno_unc_edge z w hzM hwM
    have hwz_not : ({w, z} : Finset (Fin n)) ∉ H2 := by rwa [Finset.pair_comm]
    -- Count misses of z and w on Vcov M: each edge e ∈ M has ≥ 2 misses combined!
    have hmiss_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert w ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hzw_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hwM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 z hzS; omega
    have hmiss_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert z ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase w).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz.symm, hzU⟩, hwz_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hwM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 w hwS; omega
    have hedge_m : ∀ e ∈ M, 2 ≤ (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH he)).1
      have hcard_eq2 : ∀ P : Fin n → Prop, [DecidablePred P] →
          (∀ x ∈ ({u, v} : Finset (Fin n)), P x) → (({u, v} : Finset (Fin n)).filter P).card = 2 := by
        intro P _ hall
        have heq : ({u, v} : Finset (Fin n)).filter P = {u, v} := Finset.filter_true_of_mem hall
        rw [heq, Finset.card_pair huv]
      by_cases hzu : ({z, u} : Finset (Fin n)) ∈ H2 <;> by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · have h2 : (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hwx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxu | hxv
            · exact hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv (hxu ▸ hwx)
            · exact hno_aug z w u v hwz.symm hzM hwM he hzu (hxv ▸ hwx))
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hzv⟩⟩
        have hwv : ({w, v} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w u v hwz.symm hzM hwM he hzu h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hwv⟩⟩
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hzu⟩⟩
        have hwu : ({w, u} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hwu⟩⟩
        omega
      · have h1 : (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hzx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hzu hzx; exact hzv hzx)
        omega
    have hsum_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hsum_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hge : 2 * M.card ≤ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      rw [hsum_z, hsum_w, ← Finset.sum_add_distrib]
      calc 2 * M.card = M.sum (fun _ => 2) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hedge_m
    omega
  -- CLAIM 2: Either we cover S_all immediately with a 3-block t*, OR Vcov M ⊆ S_all!
  by_cases hV_sub_S : Vcov M ⊆ S_all
  · -- Now S_all = Vcov M ∪ {z} (since z is the unique vertex of S_all outside Vcov M)!
    let W_unc := U \ insert z (Vcov M)
    by_cases hW_ne : W_unc.Nonempty
    · -- Subcase 3A: W_unc ≠ ∅! Derive a contradiction!
      exfalso
      -- Every w ∈ W_unc is NOT adjacent to z in H2!
      have hW_miss : W_unc ⊆ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
        intro w hw
        obtain ⟨hwU, hwnot⟩ := Finset.mem_sdiff.mp hw
        have hwz : w ≠ z := fun h => hwnot (h ▸ Finset.mem_insert_self _ _)
        have hwM : w ∉ Vcov M := fun h => hwnot (Finset.mem_insert_of_mem h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hno_unc_edge z w hzM hwM⟩
      have hW_le2 : W_unc.card ≤ 2 := (Finset.card_le_card hW_miss).trans (hnonnb_le2 z hzS)
      by_cases hW2 : W_unc.card = 2
      · -- |W_unc| = 2: z misses BOTH w1, w2 ∈ W_unc, so z is H2-adjacent to EVERY v ∈ Vcov M!
        -- Therefore NO v ∈ Vcov M is H2-adjacent to w1 or w2!
        -- Pick ANY y ∈ Vcov M ⊆ S_all: y misses BOTH w1, w2, so y ∈ D0 \ C0 and {y, w1, w2} ∈ F,
        -- while z ∈ D0 \ C0 also has {z, w1, w2} ∈ F, violating hlin!
        obtain ⟨w₁, w₂, hw12, hWeq⟩ := Finset.card_eq_two.mp hW2
        have hw1W : w₁ ∈ W_unc := hWeq ▸ Finset.mem_insert_self _ _
        have hw2W : w₂ ∈ W_unc := hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hmiss_eq : (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) = W_unc :=
          (Finset.eq_of_subset_of_card_le hW_miss (by have := hnonnb_le2 z hzS; omega)).symm
        have hz_all_V : ∀ v ∈ Vcov M, ({z, v} : Finset (Fin n)) ∈ H2 := by
          intro v hvM
          by_contra hnot
          have hv_in : v ∈ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          rw [hmiss_eq] at hv_in
          exact (Finset.mem_sdiff.mp hv_in).2 (Finset.mem_insert_of_mem hvM)
        have hno_V_W : ∀ v ∈ Vcov M, ∀ w ∈ W_unc, ({v, w} : Finset (Fin n)) ∉ H2 := by
          intro v hvM w hwW hvw
          obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
          obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hwz : w ≠ z := fun h => (Finset.mem_sdiff.mp hwW).2 (h ▸ Finset.mem_insert_self _ _)
          have hwM : w ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_insert_of_mem h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with hva | hvb
          · exact hno_aug w z a b hwz hwM hzM heM (by rw [Finset.pair_comm, ← hva]; exact hvw)
              (hz_all_V b (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩))
          · exact hno_aug w z b a hwz hwM hzM (by rwa [Finset.pair_comm]) (by rw [Finset.pair_comm, ← hvb]; exact hvw)
              (hz_all_V a (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_self a {b}⟩))
        -- Now z has 2 non-neighbors w1, w2, so z ∈ D0 \ C0 and {z, w1, w2} ∈ F!
        have hz_t : ∃ t ∈ F, z ∈ t ∧ t.card = 3 ∧ w₁ ∈ t ∧ w₂ ∈ t := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact ((Finset.mem_filter.mp (hW_miss hw1W)).2 (hH2_nonnb_C0 z hzU hz0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1)).elim
            · obtain ⟨t, htF, hzt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hw1t : w₁ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (htmiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
              have hw2t : w₂ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (htmiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
              exact ⟨t, htF, hzt, ht3, hw1t, hw2t⟩
          · obtain ⟨a, _, hza, ha2U, hamiss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hw1a : w₁ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
            have hsub3 : ({z, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza, hzU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
            have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
            rw [Finset.card_insert_of_notMem (by simp [hzw1, hzw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨tz, htzF, hztz, htz3, hw1tz, hw2tz⟩ := hz_t
        -- Pick ANY y ∈ Vcov M: y ∈ S_all, y misses BOTH w1 and w2, so y also has a 3-block ty containing {y, w1, w2}!
        obtain ⟨y, hyM⟩ := Finset.card_pos.mp (show 0 < (Vcov M).card by omega)
        have hyS : y ∈ S_all := hV_sub_S hyM
        have hyU : y ∈ U := hVcov_sub hyM
        have hyw1 : y ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw1W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hyw2 : y ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw2W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hy_t : ∃ ty ∈ F, y ∈ ty ∧ ty.card = 3 ∧ w₁ ∈ ty ∧ w₂ ∈ ty := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact (hno_V_W y hyM w₁ hw1W (hH2_nonnb_C0 y hyU hy0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm)).elim
            · obtain ⟨ty, htyF, hyty, hty3, _, htymiss⟩ := hH2_nonnb_D0_3 y hyU hy0 (by omega)
              have hw1t : w₁ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (htymiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
              have hw2t : w₂ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (htymiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
              exact ⟨ty, htyF, hyty, hty3, hw1t, hw2t⟩
          · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have hw1a : w₁ ∈ a := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
            have hsub3 : ({y, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hya, hyU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨ty, htyF, hyty, hty3, hw1ty, hw2ty⟩ := hy_t
        have htzL := (Finset.mem_erase.mp (Finset.mem_filter.mp htzF).1).2
        have htyL := (Finset.mem_erase.mp (Finset.mem_filter.mp htyF).1).2
        have heq_t : tz = ty := unique_block_of_two hlin htzL htyL hw12 hw1tz hw2tz hw1ty hw2ty
        have hy_in_tz : y ∈ tz := heq_t ▸ hyty
        have hsub4 : ({z, y, w₁, w₂} : Finset (Fin n)) ⊆ tz := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hzy : z ≠ y := fun h => hzM (h ▸ hyM)
        have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
        have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
        have hc4 := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem (by simp [hzy, hzw1, hzw2]),
            Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc4
        omega
      · -- |W_unc| = 1, say W_unc = {w0}!
        have hW1 : W_unc.card = 1 := by have := Finset.card_pos.mpr hW_ne; omega
        obtain ⟨w₀, hWeq⟩ := Finset.card_eq_one.mp hW1
        have hw₀W : w₀ ∈ W_unc := hWeq ▸ Finset.mem_singleton_self w₀
        have hw₀U : w₀ ∈ U := (Finset.mem_sdiff.mp hw₀W).1
        have hw₀z : w₀ ≠ z := fun h => (Finset.mem_sdiff.mp hw₀W).2 (h ▸ Finset.mem_insert_self _ _)
        have hw₀M : w₀ ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_insert_of_mem h)
        -- Use x ∈ B₂: two distinct blocks a₁, a₂ ∈ T(x) are disjoint on U, so at least one avoids w₀!
        obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
        have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
        obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
        have hdisj_U : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
          have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
          exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
            (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
            (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
        obtain ⟨a, haT, hw₀_not_a⟩ : ∃ a ∈ T_of F x₀, w₀ ∉ a := by
          by_cases h1 : w₀ ∈ a₁
          · exact ⟨a₂, ha₂T, fun h2 => Finset.disjoint_left.mp hdisj_U (Finset.mem_inter.mpr ⟨h1, hw₀U⟩) (Finset.mem_inter.mpr ⟨h2, hw₀U⟩)⟩
          · exact ⟨a₁, ha₁T, h1⟩
        have haF := (Finset.mem_filter.mp haT).1
        have hx₀a := (Finset.mem_filter.mp haT).2
        have haB : (a ∩ B).Nonempty := ⟨x₀, Finset.mem_inter.mpr ⟨hx₀a, hx₀B⟩⟩
        have ha2U : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haF).2
        -- First: z ∉ a! (If z ∈ a, then hitB(z) ≥ 1 ⇒ z ∈ D₁ ⇒ a is unique Fhit at z ⇒ {z, w₀} ∈ H2, contradiction!)
        have hz_not_a : z ∉ a := by
          intro hza
          have hz_hit_pos : 0 < hitB_of F B z := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hza, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          rcases hcase with ⟨hz0, _⟩ | ⟨hz1, hzT⟩
          · omega
          · obtain ⟨a', ha'Fh, hza', _, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B z ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hza', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hza, haB⟩)
            exact hno_unc_edge z w₀ hzM hw₀M (ha'miss w₀ hw₀U hw₀z (ha'_eq ▸ hw₀_not_a))
        -- Therefore a ∩ U ⊆ Vcov M (size ≥ 2), and EVERY y ∈ a ∩ U is in D₁ and H2-adjacent to w₀!
        have haU_sub_M : a ∩ U ⊆ Vcov M := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyz : y ≠ z := fun h => hz_not_a (h ▸ hya)
          have hyw : y ≠ w₀ := fun h => hw₀_not_a (h ▸ hya)
          by_contra hyM
          have hyW : y ∈ W_unc := Finset.mem_sdiff.mpr ⟨hyU, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'; exact hyz rfl; exact hyM h'⟩
          rw [hWeq] at hyW; exact hyw (Finset.mem_singleton.mp hyW)
        have haU_adj_w0 : ∀ y ∈ a ∩ U, ({w₀, y} : Finset (Fin n)) ∈ H2 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyS : y ∈ S_all := hV_sub_S (haU_sub_M hy)
          have hy_hit_pos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨hy1, hyT⟩
          · omega
          · obtain ⟨a', ha'Fh, hya', _, ha'miss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hya', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hya, haB⟩)
            rw [Finset.pair_comm]
            exact ha'miss w₀ hw₀U (fun h => hw₀_not_a (h ▸ hya)) (ha'_eq ▸ hw₀_not_a)
        -- Every y ∈ a ∩ U has its M-partner NOT H2-adjacent to z (else aug path w₀ — y — y' — z)!
        -- But z has AT MOST ONE non-neighbor in Vcov M (since w₀ is already a non-neighbor of z)!
        -- Contradiction since |a ∩ U| ≥ 2 ⇒ ≥ 2 distinct M-partners!
        have hz_miss_le1 : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert w₀ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with hvw | hv'
            · rw [hvw]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀z, hw₀U⟩, hno_unc_edge z w₀ hzM hw₀M⟩
            · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => hw₀M (Finset.mem_filter.mp h).1)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ U).card)
        have hpartner : ∀ y ∈ a ∩ U, ∃ p ∈ Vcov M, ({y, p} : Finset (Fin n)) ∈ M ∧ ({z, p} : Finset (Fin n)) ∉ H2 := by
          intro y hy
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp (haU_sub_M hy)
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · refine ⟨v, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, hyu.symm ▸ heM, fun hzv => ?_⟩
            exact hno_aug w₀ z u v hw₀z hw₀M hzM heM (haU_adj_w0 u (hyu ▸ hy)) hzv
          · refine ⟨u, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_self u {v}⟩, by rw [hyv, Finset.pair_comm]; exact heM, fun hzu => ?_⟩
            exact hno_aug w₀ z v u hw₀z hw₀M hzM (by rwa [Finset.pair_comm]) (haU_adj_w0 v (hyv ▸ hy)) hzu
        obtain ⟨p₁, hp₁M, he₁M, hp₁not⟩ := hpartner y₁ hy₁
        obtain ⟨p₂, hp₂M, he₂M, hp₂not⟩ := hpartner y₂ hy₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_le1 _
          (Finset.mem_filter.mpr ⟨hp₁M, hp₁not⟩) _ (Finset.mem_filter.mpr ⟨hp₂M, hp₂not⟩)
        subst hp12
        -- Since p₁ ∈ {y₁, p₁} ∈ M and p₁ ∈ {y₂, p₁} ∈ M, by pairwise-disjointness of M, {y₁, p₁} = {y₂, p₁} ⇒ y₁ = y₂!
        have heqM : ({y₁, p₁} : Finset (Fin n)) = {y₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd he₁M he₂M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hy₁_in : y₁ ∈ ({y₂, p₁} : Finset (Fin n)) := heqM ▸ Finset.mem_insert_self _ _
        have hy₁_ne_p₁ : y₁ ≠ p₁ := by
          have hc := (hH2_props {y₁, p₁} (hMH he₁M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in
        exact hy12 (hy₁_in.resolve_right hy₁_ne_p₁)
    · -- Subcase 3B: W_unc = ∅, so U = insert z (Vcov M), u = 2|M| + 1 (odd), S_all = U!
      have hU_eq : U = insert z (Vcov M) := by
        ext w; constructor
        · intro hwU; by_contra hn; exact hW_ne ⟨w, Finset.mem_sdiff.mpr ⟨hwU, hn⟩⟩
        · intro hw; rcases Finset.mem_insert.mp hw with rfl | hwM; exact hzU; exact hVcov_sub hwM
      have hS_eq_U : S_all = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [hU_eq, Finset.card_insert_of_notMem hzM]
        have hsub : insert z (Vcov M) ⊆ S_all := Finset.insert_subset hzS hV_sub_S
        have hc := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hzM] at hc)
      -- Count D₁ = U \ D₀: from x₀ ∈ B₂, |D₁| ≥ 4!
      obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
      have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
      obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
      have hdisj_a12 : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
        have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
        have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
        exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
          (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
          (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
      have hU1_ge4 : 4 ≤ (U \ D0_of F B).card := by
        have hsub : (a₁ ∩ U) ∪ (a₂ ∩ U) ⊆ U \ D0_of F B := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy1
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₁T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁T).2, hx₀B⟩⟩⟩⟩
            omega
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy2
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₂T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂T).2, hx₀B⟩⟩⟩⟩
            omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_a12] at hc
        have h1 : 2 ≤ (a₁ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).2
        have h2 : 2 ≤ (a₂ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).2
        omega
      by_cases hD03 : ∃ y₀ ∈ D0_of F B, (T_of F y₀).card = U.card - 2
      · -- Case 3B-i: Some y₀ ∈ D0 \ C0 has a 3-block t₀ ∈ F disjoint from B!
        -- Take U' = U \ t₀ (even size u - 3 ≥ 4), apply dirac_perfect_matching to H2[U'], and add t₀!
        obtain ⟨y₀, hy₀D, hy₀T⟩ := hD03
        obtain ⟨hy₀U, hy₀0⟩ := Finset.mem_filter.mp hy₀D
        obtain ⟨t₀, ht₀F, hy₀t₀, ht₀3, ht₀_disjB, _⟩ := hH2_nonnb_D0_3 y₀ hy₀U hy₀0 hy₀T
        have ht₀_sub_U : t₀ ⊆ U := fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp ht₀_disjB hw)
        let U' := U \ t₀
        have hU'_card : U'.card = U.card - 3 := by
          have h := Finset.card_sdiff_add_card_eq_card ht₀_sub_U
          change U'.card + t₀.card = U.card at h; omega
        have hU'_even : Even U'.card := by
          have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
          refine ⟨M.card - 1, ?_⟩; omega
        -- Every y ∈ t₀ has |T(y)| ≤ u - 2 (since t₀ has 3 points in U), so y ∈ D0 (since S_all = U)!
        -- Therefore U \ D0 ⊆ U'!
        have hU1_sub_U' : U \ D0_of F B ⊆ U' := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyU, fun hyt₀ => ?_⟩
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          have hyT_le : (T_of F y).card ≤ U.card - 2 := by
            by_contra hgt
            have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
            have hTeq : (T_of F y).card = U.card - 1 := by omega
            have h2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hTeq t₀ (Finset.mem_filter.mpr ⟨ht₀F, hyt₀⟩)
            have ht₀inter : t₀ ∩ U = t₀ := Finset.inter_eq_left.mpr ht₀_sub_U
            rw [ht₀inter, ht₀3] at h2; omega
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨_, hyT1⟩
          · exact hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)
          · omega
        let H2' := H2.filter (fun e => e ⊆ U')
        have hdirac : ∀ v ∈ U', U'.card ≤ 2 * (U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2')).card := by
          intro v hvU'
          have hvU : v ∈ U := (Finset.mem_sdiff.mp hvU').1
          have hvS : v ∈ S_all := hS_eq_U ▸ hvU
          have heq_f : U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2') =
              (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∈ H2) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_erase, H2']
            constructor
            · rintro ⟨hwU', hwv, hwH, _⟩; exact ⟨⟨hwv, hwU'⟩, hwH⟩
            · rintro ⟨⟨hwv, hwU'⟩, hwH⟩
              refine ⟨hwU', hwv, hwH, fun x hx => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact hvU'; exact hwU'
          rw [heq_f]
          have hpart := Finset.card_filter_add_card_filter_not (s := U'.erase v) (fun w => ({v, w} : Finset (Fin n)) ∈ H2)
          rw [Finset.card_erase_of_mem hvU'] at hpart
          by_cases hu9 : 9 ≤ U.card
          · have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase v Finset.sdiff_subset))).trans (hnonnb_le2 v hvS)
            omega
          · -- U.card = 7 (since odd and ≥ 7 and < 9), so U'.card = 4!
            -- Since |U \ D0| ≥ 4 and U \ D0 ⊆ U', U' = U \ D0, so v ∈ U \ D0 ⇒ hitB v = 1 ⇒ misses ≤ 1 vertex!
            have hU7 : U.card = 7 := by
              have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
              have hu7' : 7 ≤ U.card := hu7
              omega
            have hU'4 : U'.card = 4 := by omega
            have hU'_eq : U \ D0_of F B = U' := Finset.eq_of_subset_of_card_le hU1_sub_U' (by omega)
            have hvU1 : v ∈ U \ D0_of F B := hU'_eq.symm ▸ hvU'
            have hv_hit : hitB_of F B v ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hvU1).2 (Finset.mem_filter.mpr ⟨hvU, h0⟩)
            obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hvS
            rcases hcase with ⟨hv0, _⟩ | ⟨hv1, hvT⟩
            · exact (hv_hit hv0).elim
            · obtain ⟨a, _, hva, ha2U, hamiss⟩ := hH2_nonnb_D1 v hvU hv1 hvT
              have hsub : (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase v := by
                intro w hw
                obtain ⟨hwer, hnotH⟩ := Finset.mem_filter.mp hw
                obtain ⟨hwv, hwU'⟩ := Finset.mem_erase.mp hwer
                have hwU := (Finset.mem_sdiff.mp hwU').1
                refine Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
                by_contra hwa; exact hnotH (hamiss w hwU hwv hwa)
              have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 :=
                (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hva, hvU⟩), ha2U])
              omega
        obtain ⟨M', hM'H, hM'pd, hM'cov⟩ := dirac_perfect_matching U' H2'
          (fun e he => ⟨(hH2_props e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩) hU'_even hdirac
        have hM'H2 : M' ⊆ H2 := hM'H.trans (Finset.filter_subset _ _)
        refine Or.inl ⟨insert t₀ M', Finset.insert_subset ht₀F (hM'H2.trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro a ha b hb hne
          have hdisj_t0 : ∀ c ∈ M', Disjoint t₀ c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hM'H hc)).2 hwc)).2 hwt
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hne rfl).elim
          · exact hdisj_t0 b hb'
          · exact (hdisj_t0 a ha').symm
          · exact hM'pd ha' hb' hne
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ht₀_disjB
          · exact pair_mem_H2_disjoint (hM'H2 ha')
        · intro w hwS
          have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
          by_cases hwt : w ∈ t₀
          · exact mem_Vcov_iff.mpr ⟨t₀, Finset.mem_insert_self _ _, hwt⟩
          · obtain ⟨e, heM', hwe⟩ := mem_Vcov_iff.mp (hM'cov (Finset.mem_sdiff.mpr ⟨hwU, hwt⟩))
            exact mem_Vcov_iff.mpr ⟨e, Finset.mem_insert_of_mem heM', hwe⟩
      · -- Case 3B-ii: NO y₀ ∈ D0 has |T(y₀)| = u - 2! So U = C0 ⊔ D1!
        -- Every y ∈ U \ D0 has hitB(y) = 1 and |T(y)| = u - 1, so every a ∈ F_hit has |a ∩ U| = 2 and a ∩ U ⊆ U \ D0!
        -- Therefore 2 * |F_hit| = |U \ D0| = u - |D0| ≥ 4, so |B0| ≥ b - |F_hit| ≥ |D0| + 2!
        have hU_C0_D1 : ∀ y ∈ U, (hitB_of F B y = 0 ∧ (T_of F y).card = U.card - 1) ∨
            (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1) := by
          intro y hyU
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact Or.inl ⟨hy0, hTeq⟩
            · exact (hD03 ⟨y, Finset.mem_filter.mpr ⟨hyU, hy0⟩, by omega⟩).elim
          · exact Or.inr ⟨hy1, hyT⟩
        -- Sum of hitB on U \ D0 is EXACTLY |U \ D0| (since every y ∈ U \ D0 has hitB = 1)!
        have hhit_D1 : ∀ y ∈ U \ D0_of F B, hitB_of F B y = 1 := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          rcases hU_C0_D1 y hyU with ⟨hy0, _⟩ | ⟨hy1, _⟩
          · exact (hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)).elim
          · exact hy1
        have hFhit_le : 2 * (Fhit_of F B).card ≤ (U \ D0_of F B).card := by
          have h2 := two_mul_Fhit_le_sum_hitB (L := L) (B := B)
          have hsum : (U \ D0_of F B).sum (hitB_of F B) = (U \ D0_of F B).card := by
            calc (U \ D0_of F B).sum (hitB_of F B)
                = (U \ D0_of F B).sum (fun _ => 1) := Finset.sum_congr rfl hhit_D1
              _ = (U \ D0_of F B).card := by simp
          exact h2.trans (le_of_eq hsum)
        have hB0_ge : (D0_of F B).card + 2 ≤ (B0_of F B).card := by
          have hBpart : (B0_of F B).card + (B1_of F B).card + (B2_of F B).card = B.card := card_B_partition hdb
          have hFh : (Fhit_of F B).card = (B1_of F B).card + 2 * (B2_of F B).card := card_Fhit_eq_B1_add_two_B2 hB hlin hdb
          have hUpart : (U \ D0_of F B).card + (D0_of F B).card = U.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hub' : U.card ≤ B.card := hub
          omega
        -- Ensure the uncovered vertex z_star is in D1 (if z ∈ C0, swap with any y ∈ U \ D0)!
        by_cases hz1 : hitB_of F B z = 1
        · refine Or.inr ⟨z, hzU, hz1, hB0_ge, M, hMH, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), ?_⟩
          intro w hw
          obtain ⟨hwz, hwU⟩ := Finset.mem_erase.mp hw
          rw [hU_eq] at hwU
          exact (Finset.mem_insert.mp hwU).resolve_left hwz
        · -- z ∈ C0! Pick any y ∈ U \ D0 (nonempty since |U \ D0| ≥ 4); y ∈ Vcov M, say {y, y'} ∈ M.
          -- Since z ∈ C0, {z, y'} ∈ H2, so M' = insert {z, y'} (M.erase {y, y'}) leaves y ∈ D1 uncovered!
          have hz0 : hitB_of F B z = 0 := by rcases hU_C0_D1 z hzU with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact (hz1 h).elim
          have hzT : (T_of F z).card = U.card - 1 := by rcases hU_C0_D1 z hzU with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          obtain ⟨y, hyU1⟩ := Finset.card_pos.mp (show 0 < (U \ D0_of F B).card by omega)
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyU1).1
          have hy1 : hitB_of F B y = 1 := hhit_D1 y hyU1
          have hyz : y ≠ z := fun h => by rw [h] at hy1; omega
          have hyM : y ∈ Vcov M := by rw [hU_eq] at hyU; exact (Finset.mem_insert.mp hyU).resolve_left hyz
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp hyM
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hswap_C0 : ∀ p : Fin n, ({y, p} : Finset (Fin n)) ∈ M →
              ∃ M' ⊆ H2, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                (∀ a ∈ M', Disjoint a B) ∧ U.erase y ⊆ Vcov M' := by
            intro p hypM
            have hpU : p ∈ U := (hH2_props {y, p} (hMH hypM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
            have hpz : p ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{y, p}, hypM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩)
            have hzpH2 : ({z, p} : Finset (Fin n)) ∈ H2 := hH2_nonnb_C0 z hzU hz0 hzT p hpU hpz
            have hMe_pd : ((M.erase {y, p} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
              hMpd.subset (Finset.erase_subset _ _)
            have hz_not : z ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
              exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
            have hp_not : p ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hpf⟩ := mem_Vcov_iff.mp h
              obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
              exact Finset.disjoint_left.mp (hMpd hypM hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self p)) hpf
            let M' := insert ({z, p} : Finset (Fin n)) (M.erase {y, p})
            refine ⟨M', Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH),
              matching_insert_pair hMe_pd hz_not hp_not, fun a ha => pair_mem_H2_disjoint (Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH) ha), ?_⟩
            intro w hw
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            by_cases hwz : w = z
            · exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, hwz ▸ Finset.mem_insert_self _ _⟩
            · have hwM : w ∈ Vcov M := by rw [hU_eq] at hwU; exact (Finset.mem_insert.mp hwU).resolve_left hwz
              obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
              by_cases hfe : f = {y, p}
              · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
                rcases hwf with hwy' | hwp'
                · exact (hwy hwy').elim
                · rw [hwp']
                  exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩
              · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 v (hyu ▸ heM)
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 u (hyv ▸ (by rwa [Finset.pair_comm] : ({v, u} : Finset (Fin n)) ∈ M))
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
  · -- CLAIM 2 NEGATIVE: ∃ v ∈ Vcov M with v ∉ S_all!
    -- Show this forces z ∈ D0 \ C0 with 3-block t* = {z, v, v'} where {v, v'} ∈ M, giving Case 1 immediately!
    obtain ⟨v, hvM, hvS⟩ : ∃ v ∈ Vcov M, v ∉ S_all := by
      by_contra hall; push Not at hall; exact hV_sub_S hall
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
    obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
    have hkill : ∀ v' : Fin n, v ≠ v' → ({v, v'} : Finset (Fin n)) ∈ M →
        ∃ M' ⊆ F, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (∀ c ∈ M', Disjoint c B) ∧ S_all ⊆ Vcov M' := by
      intro v' hvv' hvv'M
      have hv'U : v' ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      have hvU : v ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_self v {v'})
      have hzv'_not : ({z, v'} : Finset (Fin n)) ∉ H2 := hno_swap1 v v' hvv'M hvS
      have hzv'_ne : v' ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
      have hzv_ne : v ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_self v {v'}⟩)
      -- If z is NOT H2-adjacent to v either, then z has 2 non-neighbors v, v', so z ∈ D0 \ C0 has 3-block t* = {z, v, v'}!
      by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · -- z IS H2-adjacent to v!
        exfalso
        -- First: v' ∈ S_all (else swap {v, v'} for {z, v}!)
        have hv'S : v' ∈ S_all := by
          by_contra hv'not
          exact hno_swap1 v' v (by rwa [Finset.pair_comm]) hv'not hzv
        -- Every H2-neighbor of v' in U \ {v'} must be:
        -- - NOT outside Vcov M (else aug path z — v — v' — w! Wait: for w = z, {v', z} ∉ H2 already!)
        -- - NOT in any edge f = {a₁, a₂} ∈ M \ {{v, v'}} where z is H2-adjacent to the partner of w in f (by hno_swap2)!
        -- How many vertices in Vcov M \ {v, v'} can z MISS? At most ONE (since v' is already a non-neighbor of z)!
        -- So at most ONE edge f_bad ∈ M \ {{v, v'}} contains a non-neighbor of z!
        -- Therefore every H2-neighbor of v' in U \ {v'} lies in {v} ∪ (at most 1 vertex from f_bad, namely the partner of z's non-neighbor, OR if z misses BOTH? No, z misses ≤ 1 vertex outside {v'}!)
        -- Wait: z misses at most 1 vertex p in U \ {z, v'}.
        -- So AT MOST 1 vertex in Vcov M \ {v, v'} has its M-partner NOT H2-adjacent to z (namely the M-partner of p)!
        -- Hence v' has AT MOST 2 H2-neighbors in U \ {v'} (v and the M-partner of p), contradicting deg_{H2}(v') ≥ u - 3 ≥ 4!
        have hz_miss_other : ((U.erase z).erase v' |>.filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert v' (((U.erase z).erase v').filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzv'_ne, hv'U⟩, hzv'_not⟩
            · obtain ⟨hwer, hnot⟩ := Finset.mem_filter.mp hw'
              exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwer, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        let Nv' := U.filter (fun w => w ≠ v' ∧ ({v', w} : Finset (Fin n)) ∈ H2)
        have hNv'_ge4 : 4 ≤ Nv'.card := by
          have h1 : U.card - 3 ≤ Nv'.card := hdegH2_ge v' hv'S
          have hu7' : 7 ≤ U.card := hu7
          omega
        -- Every w ∈ Nv' \ {v} lies in Vcov (M.erase {v, v'}) AND its M-partner misses z!
        have hNv'_sub_Vcov : Nv'.erase v ⊆ Vcov (M.erase {v, v'}) := by
          intro w hw
          obtain ⟨hwv, hwNv'⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwU, hwv', hv'w⟩ := Finset.mem_filter.mp hwNv'
          have hwz : w ≠ z := fun h => hzv'_not (by rw [Finset.pair_comm]; exact h ▸ hv'w)
          by_contra hnot
          have hwM : w ∉ Vcov M := by
            intro h; obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp h
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl; exact hwv rfl; exact hwv' rfl
            · exact hnot (mem_Vcov_iff.mpr ⟨f, Finset.mem_erase.mpr ⟨hfe, hfM⟩, hwf⟩)
          exact hno_aug z w v v' hwz.symm hzM hwM hvv'M hzv (by rwa [Finset.pair_comm])
        have hNv'_er_ge3 : 3 ≤ (Nv'.erase v).card := by
          have := Finset.card_erase_le (a := v) (s := Nv')
          by_cases h : v ∈ Nv'
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nv'.erase v).card)
        have hpartner_miss : ∀ w ∈ Nv'.erase v, ∃ p ∈ ((U.erase z).erase v').filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2),
            ({w, p} : Finset (Fin n)) ∈ M.erase {v, v'} := by
          intro w hw
          obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp (hNv'_sub_Vcov hw)
          obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
          obtain ⟨a₁, a₂, ha12, rfl⟩ := pair_eq_of_card_two (hH2_props f (hMH hfM)).1
          have hv'w : ({v', w} : Finset (Fin n)) ∈ H2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwa1 | hwa2
          · have ha2U : a₂ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            have ha2z : a₂ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩)
            have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            refine ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha2v', Finset.mem_erase.mpr ⟨ha2z, ha2U⟩⟩,
              fun hza2 => hno_swap2 v v' a₁ a₂ hvv'M hfM hfne.symm hvS (hwa1 ▸ hv'w) hza2⟩, hwa1.symm ▸ hf⟩
          · have ha1U : a₁ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_self a₁ {a₂})
            have ha1z : a₁ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_self a₁ {a₂}⟩)
            have ha1v' : a₁ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_self a₁ {a₂})
            have hfne' : ({v, v'} : Finset (Fin n)) ≠ {a₂, a₁} := by rw [Finset.pair_comm a₂ a₁]; exact hfne.symm
            have hf' : ({w, a₁} : Finset (Fin n)) ∈ M.erase {v, v'} := by rw [hwa2, Finset.pair_comm a₂ a₁]; exact hf
            refine ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha1v', Finset.mem_erase.mpr ⟨ha1z, ha1U⟩⟩,
              fun hza1 => hno_swap2 v v' a₂ a₁ hvv'M (by rwa [Finset.pair_comm]) hfne' hvS (hwa2 ▸ hv'w) hza1⟩, hf'⟩
        obtain ⟨p₁, hp₁, hf₁⟩ := hpartner_miss w₁ hw₁
        obtain ⟨p₂, hp₂, hf₂⟩ := hpartner_miss w₂ hw₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_other _ hp₁ _ hp₂
        subst hp12
        have hf1M := Finset.mem_of_mem_erase hf₁
        have hf2M := Finset.mem_of_mem_erase hf₂
        have heqf : ({w₁, p₁} : Finset (Fin n)) = {w₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd hf1M hf2M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hw1_in : w₁ ∈ ({w₂, p₁} : Finset (Fin n)) := heqf ▸ Finset.mem_insert_self _ _
        have hw1_ne_p1 : w₁ ≠ p₁ := by
          have hc := (hH2_props {w₁, p₁} (hMH hf1M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
        exact hw12 (hw1_in.resolve_right hw1_ne_p1)
      · -- z misses BOTH v and v'! So z ∈ D0 \ C0 and t* = {z, v, v'} ∈ F disjoint from B!
        have ht_ex : ∃ t ∈ F, t = {z, v, v'} ∧ Disjoint t B := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact (hzv (hH2_nonnb_C0 z hzU hz0 hTeq v hvU hzv_ne)).elim
            · obtain ⟨t, htF, hzt, ht3, ht_disjB, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hvt : v ∈ t := by by_contra hn; exact hzv (htmiss v hvU hzv_ne hn)
              have hv't : v' ∈ t := by by_contra hn; exact hzv'_not (htmiss v' hv'U hzv'_ne hn)
              have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ t := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              have hteq : t = {z, v, v'} := (Finset.eq_of_subset_of_card_le hsub3 (by
                rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv']; omega)).symm
              exact ⟨t, htF, hteq, ht_disjB⟩
          · obtain ⟨a', _, hza', ha'2U, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hva' : v ∈ a' := by by_contra hn; exact hzv (ha'miss v hvU hzv_ne hn)
            have hv'a' : v' ∈ a' := by by_contra hn; exact hzv'_not (ha'miss v' hv'U hzv'_ne hn)
            have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ a' ∩ U := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza', hzU⟩
              · exact Finset.mem_inter.mpr ⟨hva', hvU⟩
              · exact Finset.mem_inter.mpr ⟨hv'a', hv'U⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv'] at hc3
            omega
        obtain ⟨t, htF, hteq, ht_disjB⟩ := ht_ex
        let M' := insert t (M.erase {v, v'})
        refine ⟨M', Finset.insert_subset htF (((Finset.erase_subset _ _).trans hMH).trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro c₁ hc₁ c₂ hc₂ hne
          have hdisj_t : ∀ c ∈ M.erase {v, v'}, Disjoint t c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => by
              rw [hteq] at hwt; simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
              obtain ⟨hcne, hcM⟩ := Finset.mem_erase.mp hc
              rcases hwt with hwz | hwv | hwv'
              · exact hzM (mem_Vcov_iff.mpr ⟨c, hcM, hwz ▸ hwc⟩)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_self v {v'}) (hwv ▸ hwc)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwc)
          rcases Finset.mem_insert.mp hc₁ with rfl | h1' <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact hdisj_t c₂ h2'
          · exact (hdisj_t c₁ h1').symm
          · exact hMpd (Finset.mem_of_mem_erase h1') (Finset.mem_of_mem_erase h2') hne
        · intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ht_disjB
          · exact pair_mem_H2_disjoint (hMH (Finset.mem_of_mem_erase hc'))
        · intro w hwS
          by_cases hwz : w = z
          · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ hwz ▸ Finset.mem_insert_self _ _⟩
          · obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp (hS_unique w hwS hwz)
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with hva | hvb
    · exact Or.inl (hkill b (hva.trans_ne hab) (hva ▸ heM))
    · exact Or.inl (hkill a (hvb.trans_ne hab.symm) (hvb ▸ (by rwa [Finset.pair_comm] : ({b, a} : Finset (Fin n)) ∈ M)))

end E19PairwiseBCollision

/-! Part 3B: Theorems 1 (`C₀ = ∅`), 2 (`|D₀| ≤ |B₀| + |B₁|`), and 3 (`5|C₀| ≥ 3u + 2`). -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

/-- Helper: given `M ⊆ LU(B)` pairwise-disjoint and disjoint from `B` covering `S_all`,
if `∃ y ∈ U, hitB y ≤ 1`, then at least 2 vertices of `U` have `|(LU \ M).filter (y ∈ ·)| ≤ u - 2`. -/
private lemma card_Ugood_ge_two_of_M {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} {M : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMF : M ⊆ LU_of L B) (hMd : ∀ a ∈ M, Disjoint a B)
    (hu3 : 3 ≤ (U_of B).card)
    {y₀ : Fin n} (hy₀U : y₀ ∈ U_of B) (_hy₀hit : hitB_of (LU_of L B) B y₀ ≤ 1)
    (hcov_y0 : (T_of (LU_of L B) y₀).card = (U_of B).card - 1 → y₀ ∈ Vcov M) :
    2 ≤ ((U_of B).filter (fun y => ((LU_of L B \ M).filter (fun a => y ∈ a)).card ≤ (U_of B).card - 2)).card := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
  let U_good := U.filter (fun y => (R y).card ≤ U.card - 2)
  have hT_le : ∀ y ∈ U, (T_of F y).card ≤ U.card - 1 := fun y hy => deg_LU_u_le hlin hcov hy
  have hR_le_T : ∀ v, (R v).card ≤ (T_of F v).card := fun v =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hR_cov : ∀ y ∈ U, y ∈ Vcov M → (R y).card ≤ U.card - 2 := by
    intro y hyU hyM
    obtain ⟨a, haM, hya⟩ := mem_Vcov_iff.mp hyM
    have haT : a ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF haM, hya⟩
    have hsub : R y ⊆ (T_of F y).erase a := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 (h ▸ haM),
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1, (Finset.mem_filter.mp hc).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haT] at hc
    have hTle := hT_le y hyU
    omega
  by_cases hy0M : y₀ ∈ Vcov M
  · obtain ⟨a, haM, _⟩ := mem_Vcov_iff.mp hy0M
    have haU : a ⊆ U := fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp (hMd a haM) hw)
    have ha2 : 2 ≤ a.card := by
      have h2 := (Finset.mem_filter.mp (hMF haM)).2
      exact h2.trans (Finset.card_le_card Finset.inter_subset_left)
    have hsub : a ⊆ U_good := fun w hw =>
      Finset.mem_filter.mpr ⟨haU hw, hR_cov w (haU hw) (mem_Vcov_iff.mpr ⟨a, haM, hw⟩)⟩
    exact ha2.trans (Finset.card_le_card hsub)
  · have hTlt : (T_of F y₀).card ≠ U.card - 1 := fun h => hy0M (hcov_y0 h)
    have hTle := hT_le y₀ hy₀U
    have hnot_all2 : ¬ ∀ a ∈ T_of F y₀, (a ∩ U).card = 2 := by
      intro hall; exact hTlt ((T_card_eq_u_sub_one_iff hlin hcov hy₀U).mpr hall)
    push Not at hnot_all2
    obtain ⟨a, haT, ha_ne2⟩ := hnot_all2
    have haF := (Finset.mem_filter.mp haT).1
    have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haF).2
    have ha3 : 3 ≤ (a ∩ U).card := by omega
    have hsub : a ∩ U ⊆ U_good := by
      intro w hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_filter.mpr ⟨hwU, ?_⟩
      have hwTle := hT_le w hwU
      have hwTne : (T_of F w).card ≠ U.card - 1 := fun h => by
        have h2 := (T_card_eq_u_sub_one_iff hlin hcov hwU).mp h a (Finset.mem_filter.mpr ⟨haF, hwa⟩)
        change (a ∩ U).card = 2 at h2
        omega
      have hRle := hR_le_T w
      omega
    exact (by omega : 2 ≤ (a ∩ U).card).trans (Finset.card_le_card hsub)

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

/-- Helper: Case 2 closure (used by both Theorem 1 and Theorem 2). -/
private theorem close_case2_helper {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B, ∀ c ∈ LU_of L B, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (z_star : Fin n) (hzU : z_star ∈ U_of B) (hz1 : hitB_of (LU_of L B) B z_star = 1)
    (hB0_ge : (D0_of (LU_of L B) B).card + 2 ≤ (B0_of (LU_of L B) B).card)
    (M : Finset (Finset (Fin n))) (hMH : M ⊆ H2_of L B)
    (hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hMd : ∀ a ∈ M, Disjoint a B) (hMcov : (U_of B).erase z_star ⊆ Vcov M) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  set G := crossG L B with hG_def
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hcolG : ∀ y ∈ U, (col G y).card + hitB_of F B y = B.card := fun y hy => col_crossG_card hB hsize hlin hcov hy
  have hrowG : ∀ x ∈ B, (row G x).card + 2 * (T_of F x).card ≤ U.card := fun x hx => row_crossG_le_sub_two_mul hB hlin hcov hx
  have hMF : M ⊆ F := hMH.trans (Finset.filter_subset _ _)
  have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
  have hR_le_T : ∀ v, (R v).card ≤ (T_of F v).card := fun v =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hR_cov : ∀ y ∈ U, y ≠ z_star → (R y).card ≤ U.card - 2 := by
    intro y hyU hyz
    obtain ⟨a, haM, hya⟩ := mem_Vcov_iff.mp (hMcov (Finset.mem_erase.mpr ⟨hyz, hyU⟩))
    have haT : a ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF haM, hya⟩
    have hsub : R y ⊆ (T_of F y).erase a := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 (h ▸ haM),
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1, (Finset.mem_filter.mp hc).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haT] at hc
    have hTle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    omega
  have hB0_lt : (B0_of F B).card + 1 ≤ B.card := by
    obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
    have hsub : B0_of F B ⊆ B.erase x₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hx).2; rw [h] at this; omega, (Finset.mem_filter.mp hx).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀B] at hc; omega
  have hD0_eq : U.filter (fun y => (col G y).card = B.card) = D0_of F B := by
    ext y; simp only [Finset.mem_filter, D0_of]
    constructor
    · rintro ⟨hyU, hcol⟩; have := hcolG y hyU; exact ⟨hyU, by omega⟩
    · rintro ⟨hyU, h0⟩; have := hcolG y hyU; exact ⟨hyU, by omega⟩
  have hz_deg : (col G z_star).card = B.card - 1 := by
    have := hcolG z_star hzU; omega
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨cG, hcGlist, hcG⟩ := color_grid_case2 B U G B.card (by omega) hGsub hub
    (B0_of F B) (Finset.filter_subset _ _) hB0_lt
    (fun x hx y hy => B0_complete_crossG hB hlin hcov hx hy)
    (fun x hx => by
      obtain ⟨hxB, hx0⟩ := Finset.mem_sdiff.mp hx
      have hpos : 1 ≤ (T_of F x).card := by
        by_contra hlt; exact hx0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
      have hrow := hrowG x hxB
      omega)
    (fun y => (col_bound hGsub y).1)
    z_star hzU hz_deg (by rw [hD0_eq]; omega) (by omega) z0
    (fun e => Finset.univ \ ((R e.1).image d ∪ (R e.2).image d))
    (fun e he hxB0 => by
      have hyU := (Finset.mem_product.mp (hGsub he)).2
      have hl := lists_card_ge R d e
      have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp hxB0).2; omega
      have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
      omega)
    (fun e he hne => by
      have hxB := (Finset.mem_product.mp (hGsub he)).1
      have hyU := (Finset.mem_product.mp (hGsub he)).2
      have hl := lists_card_ge R d e
      have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
      have hRy : (R e.2).card ≤ U.card - 2 := hR_cov e.2 hyU hne
      omega)
    (fun e he => by
      have hxB := (Finset.mem_product.mp (hGsub he)).1
      have hyU := (Finset.mem_product.mp (hGsub he)).2
      have hl := lists_card_ge R d e
      have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
      have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
      omega)
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d
    (fun a ha c hc hne hmeet => hd a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
    cG (fun e he => (Finset.mem_sdiff.mp (hcGlist e he)).2) hcG

/-- **Theorem 1**: If `C₀(B) = ∅`, then `L` is `n`-colorable (ALL `n ≥ 14`). -/
private theorem close_C0_empty {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (hC0 : C0_of (LU_of L B) B = ∅) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  set G := crossG L B with hG_def
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hcolG : ∀ y ∈ U, (col G y).card + hitB_of F B y = B.card := fun y hy => col_crossG_card hB hsize hlin hcov hy
  have hrowG : ∀ x ∈ B, (row G x).card + 2 * (T_of F x).card ≤ U.card := fun x hx => row_crossG_le_sub_two_mul hB hlin hcov hx
  obtain ⟨d, hd⟩ := exists_d_chang_lawler L B hB hlin hdb hu7 hub
  rcases exists_reserved_matching L B hB hlin hcov hdb hx2_ex hu7 hub with
    ⟨M, hMF, hMpd, hMd, hMcov⟩ | ⟨z_star, hzU, hz1, hB0_ge, M, hMH, hMpd, hMd, hMcov⟩
  · rw [← hF_def] at hMF; rw [← hU_def, ← hF_def] at hMcov
    let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
    let U_good := U.filter (fun y => (R y).card ≤ U.card - 2)
    have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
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
    have hD0_R : ∀ y ∈ U, hitB_of F B y = 0 → (R y).card ≤ U.card - 3 := by
      intro y hyU hy0
      have hTle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
      have hTne : (T_of F y).card ≠ U.card - 1 := fun h => by
        have hin : y ∈ C0_of F B := Finset.mem_filter.mpr ⟨hyU, hy0, h⟩
        rw [hC0] at hin; exact Finset.notMem_empty y hin
      by_cases hT2 : (T_of F y).card = U.card - 2
      · have hyS : y ∈ Vcov M := hMcov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, by omega⟩⟩)
        have := hR_dec y hyU hyS; omega
      · have := hR_le_T y; omega
    have hD1_R : ∀ y ∈ U, hitB_of F B y ≤ 1 → (R y).card ≤ U.card - 2 := by
      intro y hyU hyhit
      by_cases hy0 : hitB_of F B y = 0
      · have := hD0_R y hyU hy0; omega
      · have hy1 : hitB_of F B y = 1 := by omega
        have hTle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
        by_cases hT1 : (T_of F y).card = U.card - 1
        · have hyS : y ∈ Vcov M := hMcov (Finset.mem_filter.mpr ⟨hyU, Or.inr ⟨hy1, hT1⟩⟩)
          have := hR_dec y hyU hyS; omega
        · have := hR_le_T y; omega
    have hB0_lt : (B0_of F B).card + 1 ≤ B.card := by
      obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
      have hsub : B0_of F B ⊆ B.erase x₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hx).2; rw [h] at this; omega, (Finset.mem_filter.mp hx).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx₀B] at hc; omega
    let z0 : Fin (n - 1) := ⟨0, by omega⟩
    obtain ⟨cG, hcGlist, hcG⟩ := color_grid_tierA B U G B.card (by omega) hGsub hub
      (B0_of F B) (Finset.filter_subset _ _) hB0_lt
      (fun x hx y hy => B0_complete_crossG hB hlin hcov hx hy)
      (fun x hx => by
        obtain ⟨hxB, hx0⟩ := Finset.mem_sdiff.mp hx
        have hpos : 1 ≤ (T_of F x).card := by by_contra hlt; exact hx0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
        have hrow := hrowG x hxB; omega)
      (fun y => (col_bound hGsub y).1)
      U_good (Finset.filter_subset _ _)
      (fun y hyU hcol => by
        have hc := hcolG y hyU
        exact Finset.mem_filter.mpr ⟨hyU, hD1_R y hyU (by omega)⟩)
      (fun ⟨y₀, hy₀U, hy₀col⟩ => by
        have hc := hcolG y₀ hy₀U
        exact card_Ugood_ge_two_of_M hlin hcov hMF hMd (by rw [← hU_def]; omega) hy₀U (by rw [← hF_def]; omega) (fun hT => by
          rw [← hU_def, ← hF_def] at hT
          by_cases h0 : hitB_of F B y₀ = 0
          · exact hMcov (Finset.mem_filter.mpr ⟨hy₀U, Or.inl ⟨h0, by omega⟩⟩)
          · exact hMcov (Finset.mem_filter.mpr ⟨hy₀U, Or.inr ⟨by omega, hT⟩⟩)))
      z0 (fun e => Finset.univ \ ((R e.1).image d ∪ (R e.2).image d))
      (fun e he hcase => by
        have hxB := (Finset.mem_product.mp (hGsub he)).1
        have hyU := (Finset.mem_product.mp (hGsub he)).2
        have hl := lists_card_ge R d e
        rcases hcase with hx0 | hcol
        · have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp hx0).2; omega
          have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
          omega
        · have hc := hcolG e.2 hyU
          have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
          have hRy : (R e.2).card ≤ U.card - 3 := hD0_R e.2 hyU (by omega)
          omega)
      (fun e he hyUg => by
        have hxB := (Finset.mem_product.mp (hGsub he)).1
        have hl := lists_card_ge R d e
        have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
        have hRy : (R e.2).card ≤ U.card - 2 := (Finset.mem_filter.mp hyUg).2
        omega)
      (fun e he => by
        have hxB := (Finset.mem_product.mp (hGsub he)).1
        have hyU := (Finset.mem_product.mp (hGsub he)).2
        have hl := lists_card_ge R d e
        have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
        have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
        omega)
    exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
      (fun a ha c hc hne => hMpd ha hc hne) d
      (fun a ha c hc hne hmeet => hd a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
      cG (fun e he => (Finset.mem_sdiff.mp (hcGlist e he)).2) hcG
  · exact close_case2_helper hn L B hB hsize hlin hcov hdb hx2_ex hu7 hub d hd z_star hzU hz1 hB0_ge M hMH hMpd hMd hMcov

/-- **Theorem 2**: If `|D₀(B)| ≤ |B₀(B)| + |B₁(B)|`, then `L` is `n`-colorable (ALL `n ≥ 14`). -/
private theorem close_B01_ge_D0 {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (hB01 : (D0_of (LU_of L B) B).card ≤ (B0_of (LU_of L B) B).card + (B1_of (LU_of L B) B).card) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  set G := crossG L B with hG_def
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hcolG : ∀ y ∈ U, (col G y).card + hitB_of F B y = B.card := fun y hy => col_crossG_card hB hsize hlin hcov hy
  have hrowG : ∀ x ∈ B, (row G x).card + 2 * (T_of F x).card ≤ U.card := fun x hx => row_crossG_le_sub_two_mul hB hlin hcov hx
  obtain ⟨d, hd⟩ := exists_d_chang_lawler L B hB hlin hdb hu7 hub
  rcases exists_reserved_matching L B hB hlin hcov hdb hx2_ex hu7 hub with
    ⟨M, hMF, hMpd, hMd, hMcov⟩ | ⟨z_star, hzU, hz1, hB0_ge, M, hMH, hMpd, hMd, hMcov⟩
  · rw [← hF_def] at hMF; rw [← hU_def, ← hF_def] at hMcov
    let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
    let B₀₁ := B0_of F B ∪ B1_of F B
    let U_good := U.filter (fun y => (R y).card ≤ U.card - 2)
    have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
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
    have hD01_R : ∀ y ∈ U, hitB_of F B y ≤ 1 → (R y).card ≤ U.card - 2 := by
      intro y hyU hyhit
      have hTle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
      by_cases hT1 : (T_of F y).card = U.card - 1
      · have hyS : y ∈ Vcov M := by
          by_cases h0 : hitB_of F B y = 0
          · exact hMcov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨h0, by omega⟩⟩)
          · exact hMcov (Finset.mem_filter.mpr ⟨hyU, Or.inr ⟨by omega, hT1⟩⟩)
        have := hR_dec y hyU hyS; omega
      · have := hR_le_T y; omega
    have hB0_lt : (B0_of F B).card + 1 ≤ B.card := by
      obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
      have hsub : B0_of F B ⊆ B.erase x₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hx).2; rw [h] at this; omega, (Finset.mem_filter.mp hx).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx₀B] at hc; omega
    have hB01_card : B₀₁.card = (B0_of F B).card + (B1_of F B).card := by
      refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h0 h1 => ?_)
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hD0_eq : U.filter (fun y => (col G y).card = B.card) = D0_of F B := by
      ext y; simp only [Finset.mem_filter, D0_of]
      constructor
      · rintro ⟨hyU, hcol⟩; have := hcolG y hyU; exact ⟨hyU, by omega⟩
      · rintro ⟨hyU, h0⟩; have := hcolG y hyU; exact ⟨hyU, by omega⟩
    have hB01_sub : B₀₁ ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hB01_deg : ∀ x ∈ B₀₁, (R x).card ≤ 1 := fun x hx => by
      have hR := hR_le_T x
      rcases Finset.mem_union.mp hx with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    let z0 : Fin (n - 1) := ⟨0, by omega⟩
    -- Choose B0_arg = ∅ if U.card + 2 ≤ B.card (so B0_arg.card ≤ U.card always holds!), else B0_of F B!
    let B0_arg : Finset (Fin n) := if U.card + 2 ≤ B.card then ∅ else B0_of F B
    have hB0_arg_sub : B0_arg ⊆ B₀₁ := by
      dsimp only [B0_arg]; split_ifs
      · exact Finset.empty_subset _
      · exact Finset.subset_union_left
    have hB0_arg_lt : B0_arg.card + 1 ≤ B.card := by
      dsimp only [B0_arg]; split_ifs
      · rw [Finset.card_empty]; omega
      · exact hB0_lt
    have hB0_arg_le_U : B0_arg.card ≤ U.card := by
      dsimp only [B0_arg]; split_ifs with hgap
      · simp
      · omega
    have hB0_arg_comp : ∀ x ∈ B0_arg, ∀ y ∈ U, (x, y) ∈ G := by
      intro x hx y hy; dsimp only [B0_arg] at hx; split_ifs at hx
      · exact (Finset.notMem_empty x hx).elim
      · exact B0_complete_crossG hB hlin hcov hx hy
    have hrestL : ∀ x ∈ B \ B0_arg, (row G x).card ≤ B.card - 2 := by
      intro x hx
      obtain ⟨hxB, hxn⟩ := Finset.mem_sdiff.mp hx
      dsimp only [B0_arg] at hxn; split_ifs at hxn with hgap
      · have := (row_bound hGsub x).1; omega
      · have hpos : 1 ≤ (T_of F x).card := by by_contra hlt; exact hxn (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
        have hrow := hrowG x hxB; omega
    obtain ⟨cG, hcGlist, hcG⟩ := color_grid_tierB B U G B.card (by omega) hGsub hub
      B0_arg B₀₁ hB0_arg_sub hB01_sub hB0_arg_lt hB0_arg_le_U hB0_arg_comp hrestL
      (fun y => (col_bound hGsub y).1)
      (by rw [hD0_eq, hB01_card]; exact hB01)
      (fun y hyU hcol x hx => by
        have hc := hcolG y hyU
        exact D0_complete_crossG hB hsize hlin hcov (Finset.mem_filter.mpr ⟨hyU, by rw [← hF_def]; omega⟩) (hB01_sub hx))
      U_good (Finset.filter_subset _ _)
      (fun y hyU hcol => by
        have hc := hcolG y hyU
        exact Finset.mem_filter.mpr ⟨hyU, hD01_R y hyU (by omega)⟩)
      (fun ⟨y₀, hy₀U, hy₀col⟩ => by
        have hc := hcolG y₀ hy₀U
        exact card_Ugood_ge_two_of_M hlin hcov hMF hMd (by rw [← hU_def]; omega) hy₀U (by rw [← hF_def]; omega) (fun hT => by
          rw [← hU_def, ← hF_def] at hT
          by_cases h0 : hitB_of F B y₀ = 0
          · exact hMcov (Finset.mem_filter.mpr ⟨hy₀U, Or.inl ⟨h0, by omega⟩⟩)
          · exact hMcov (Finset.mem_filter.mpr ⟨hy₀U, Or.inr ⟨by omega, hT⟩⟩)))
      z0 (fun e => Finset.univ \ ((R e.1).image d ∪ (R e.2).image d))
      (fun e he hxB0 => by
        have hyU := (Finset.mem_product.mp (hGsub he)).2
        have hl := lists_card_ge R d e
        have hRx : (R e.1).card = 0 := by
          dsimp only [B0_arg] at hxB0; split_ifs at hxB0
          · exact (Finset.notMem_empty _ hxB0).elim
          · have := hR_le_T e.1; have := (Finset.mem_filter.mp hxB0).2; omega
        have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
        omega)
      (fun e he hxB01 hyUg => by
        have hl := lists_card_ge R d e
        have hRx := hB01_deg e.1 hxB01
        have hRy := (Finset.mem_filter.mp hyUg).2
        omega)
      (fun e he hxB01 => by
        have hyU := (Finset.mem_product.mp (hGsub he)).2
        have hl := lists_card_ge R d e
        have hRx := hB01_deg e.1 hxB01
        have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
        omega)
      (fun e he hyUg => by
        have hxB := (Finset.mem_product.mp (hGsub he)).1
        have hl := lists_card_ge R d e
        have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
        have hRy := (Finset.mem_filter.mp hyUg).2
        omega)
      (fun e he => by
        have hxB := (Finset.mem_product.mp (hGsub he)).1
        have hyU := (Finset.mem_product.mp (hGsub he)).2
        have hl := lists_card_ge R d e
        have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
        have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
        omega)
    exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
      (fun a ha c hc hne => hMpd ha hc hne) d
      (fun a ha c hc hne hmeet => hd a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
      cG (fun e he => (Finset.mem_sdiff.mp (hcGlist e he)).2) hcG
  · exact close_case2_helper hn L B hB hsize hlin hcov hdb hx2_ex hu7 hub d hd z_star hzU hz1 hB0_ge M hMH hMpd hMd hMcov

set_option maxHeartbeats 1600000 in
/-- **Theorem 3**: If `3 * u + 2 ≤ 5 * |C₀(B)|`, then `L` is `n`-colorable (ALL `n ≥ 14`). -/
private theorem close_large_C0 {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (h5C0 : 3 * (U_of B).card + 2 ≤ 5 * (C0_of (LU_of L B) B).card) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  set G := crossG L B with hG_def
  set C₀ := C0_of F B with hC0_def
  let U₀ := U \ C₀
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hcolG : ∀ y ∈ U, (col G y).card + hitB_of F B y = B.card := fun y hy => col_crossG_card hB hsize hlin hcov hy
  have hrowG : ∀ x ∈ B, (row G x).card + 2 * (T_of F x).card ≤ U.card := fun x hx => row_crossG_le_sub_two_mul hB hlin hcov hx
  have hC₀_sub_U : C₀ ⊆ U := Finset.filter_subset _ _
  have hU₀_add : U₀.card + C₀.card = U.card := Finset.card_sdiff_add_card_eq_card hC₀_sub_U
  -- Every block containing y ∈ C₀ is a 2-block in H2 (for any other vertex in U)!
  have hC₀_pair : ∀ y ∈ C₀, ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2_of L B := by
    intro y hyC w hwU hwy
    obtain ⟨hyU, hy0, hyT⟩ := Finset.mem_filter.mp hyC
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  -- Every block in F meeting C₀ is a 2-block in H2!
  have hF_meet_C₀ : ∀ a ∈ F, ¬ Disjoint a C₀ → a.card = 2 ∧ Disjoint a B := by
    intro a haF hnd
    obtain ⟨y, hya, hyC⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨hyU, hy0, hyT⟩ := Finset.mem_filter.mp hyC
    have ha2U : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT a (Finset.mem_filter.mpr ⟨haF, hya⟩)
    have ha_disjB : Disjoint a B := Finset.disjoint_left.mpr fun x hxa hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
      omega
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have h0 : (a ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ha_disjB)
    exact ⟨by omega, ha_disjB⟩
  -- From hx2_ex: 4 ≤ U₀.card!
  have hU₀_ge4 : 4 ≤ U₀.card := by
    obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
    have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
    obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
    have hdisj_a12 : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
      have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
      have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
      exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
        (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
        (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
    have hsub : (a₁ ∩ U) ∪ (a₂ ∩ U) ⊆ U₀ := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy1
        refine Finset.mem_sdiff.mpr ⟨hyU, fun hyC => ?_⟩
        have h0 := (Finset.mem_filter.mp hyC).2.1
        have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha₁T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁T).2, hx₀B⟩⟩⟩⟩
        omega
      · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy2
        refine Finset.mem_sdiff.mpr ⟨hyU, fun hyC => ?_⟩
        have h0 := (Finset.mem_filter.mp hyC).2.1
        have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha₂T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂T).2, hx₀B⟩⟩⟩⟩
        omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_a12] at hc
    have h1 : 2 ≤ (a₁ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).2
    have h2 : 2 ≤ (a₂ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).2
    omega
  let c₀ := C₀.card
  let u₀ := U₀.card
  let q₀ := (3 * u₀) / 2
  have hc₀_ge7 : 7 ≤ c₀ := by dsimp only [c₀, u₀] at *; omega
  have hq₀_lt : q₀ + 1 ≤ c₀ := by dsimp only [c₀, u₀, q₀] at *; omega
  have hu₀_lt_c₀ : u₀ < c₀ := by dsimp only [c₀, u₀] at *; omega
  have h2c₀_le : 2 * c₀ ≤ n - 1 := by dsimp only [c₀, u₀] at *; omega
  -- Step 1: Color F₀ = {a ∈ F : Disjoint a C₀} with Fin q₀ via Chang-Lawler on V₀ = univ \ C₀!
  let F₀ := F.filter (fun a => Disjoint a C₀)
  have hd₀_ex : ∃ d₀ : Finset (Fin n) → Fin q₀,
      ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₀ a ≠ d₀ c := by
    let V₀ : Finset (Fin n) := Finset.univ \ C₀
    let n₀ := V₀.card
    let eV : {v : Fin n // v ∈ V₀} ≃ Fin n₀ := Fintype.equivFinOfCardEq (by simp [n₀])
    let proj (a : Finset (Fin n)) : Finset (Fin n₀) := Finset.univ.filter (fun i => (eV.symm i).1 ∈ a)
    have hproj_mem : ∀ a i, i ∈ proj a ↔ (eV.symm i).1 ∈ a := fun a i => by simp [proj]
    have hproj_inter : ∀ a c, proj (a ∩ c) = proj a ∩ proj c := fun a c => by
      ext i; simp [hproj_mem]
    have hproj_card : ∀ a : Finset (Fin n), Disjoint a C₀ → (proj a).card = a.card := by
      intro a ha
      refine Finset.card_bij (fun i _ => (eV.symm i).1)
        (fun i hi => (hproj_mem a i).mp hi)
        (fun i₁ _ i₂ _ heq => eV.symm.injective (Subtype.ext heq))
        (fun x hx => ?_)
      have hxV : x ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxC => Finset.disjoint_left.mp ha hx hxC⟩
      exact ⟨eV ⟨x, hxV⟩, (hproj_mem a _).mpr (by simpa using hx), by simp⟩
    have hproj_inj : ∀ a c : Finset (Fin n), Disjoint a C₀ → Disjoint c C₀ → proj a = proj c → a = c := by
      intro a c ha hc heq
      ext x; constructor
      · intro hxa
        have hxV : x ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxC => Finset.disjoint_left.mp ha hxa hxC⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj a := (hproj_mem a _).mpr (by simpa using hxa)
        rw [heq] at h1; simpa using (hproj_mem c _).mp h1
      · intro hxc
        have hxV : x ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxC => Finset.disjoint_left.mp hc hxc hxC⟩
        have h1 : eV ⟨x, hxV⟩ ∈ proj c := (hproj_mem c _).mpr (by simpa using hxc)
        rw [← heq] at h1; simpa using (hproj_mem a _).mp h1
    have hB_disjC : Disjoint B C₀ := Finset.disjoint_left.mpr fun x hxB hxC =>
      mem_U_iff.mp (hC₀_sub_U hxC) hxB
    let L₀ := (L.filter (fun a => Disjoint a C₀)).image proj
    let B' := proj B
    have hB'L₀ : B' ∈ L₀ := Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hB_disjC⟩, rfl⟩
    have hU'_eq : Finset.univ \ B' = proj U₀ := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hproj_mem, B', U₀, U, mem_U_iff]
      have hiV := (eV.symm i).2
      have hiC : (eV.symm i).1 ∉ C₀ := (Finset.mem_sdiff.mp hiV).2
      tauto
    have hU'_card : (Finset.univ \ B').card = u₀ := by
      rw [hU'_eq, hproj_card U₀ Finset.sdiff_disjoint]
    have hlin₀ : ∀ a' ∈ L₀, ∀ c' ∈ L₀, a' ≠ c' → (a' ∩ c').card ≤ 1 := by
      intro a' ha' c' hc' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
      obtain ⟨hcL, hcC⟩ := Finset.mem_filter.mp hc
      have hac : a ≠ c := fun h => hne (congrArg proj h)
      rw [← hproj_inter, hproj_card (a ∩ c) (haC.mono_left Finset.inter_subset_left)]
      exact hlin a haL c hcL hac
    have hLU₀_eq : ∀ a ∈ F₀, proj a ∈ (L₀.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card) := by
      intro a ha
      obtain ⟨haF, haC⟩ := Finset.mem_filter.mp ha
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have haB := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
      have hne' : proj a ≠ B' := fun h => haB (hproj_inj a B haC hB_disjC h)
      have haU_eq : a ∩ U₀ = a ∩ U := by
        ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, U₀]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hwC => Finset.disjoint_left.mp haC h1 hwC⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne', Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, haC⟩, rfl⟩⟩, ?_⟩
      rw [hU'_eq, ← hproj_inter, hproj_card (a ∩ U₀) (haC.mono_left Finset.inter_subset_left), haU_eq]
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
        obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
        have haB : a ≠ B := fun h => hne' (congrArg proj h)
        have h2U : 2 ≤ (a ∩ U).card := by
          rw [hU'_eq, ← hproj_inter, hproj_card (a ∩ U₀) (haC.mono_left Finset.inter_subset_left)] at ha'2
          exact ha'2.trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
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
    have haC := (Finset.mem_filter.mp ha).2
    have hcC := (Finset.mem_filter.mp hc).2
    have hne' : proj a ≠ proj c := fun h => hne (hproj_inj a c haC hcC h)
    have hmeet' : (proj a ∩ proj c).Nonempty := by
      obtain ⟨w, hw⟩ := hmeet
      obtain ⟨hwa, hwc⟩ := Finset.mem_inter.mp hw
      have hwV : w ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwC => Finset.disjoint_left.mp haC hwa hwC⟩
      exact ⟨eV ⟨w, hwV⟩, Finset.mem_inter.mpr ⟨(hproj_mem a _).mpr (by simpa using hwa), (hproj_mem c _).mpr (by simpa using hwc)⟩⟩
    exact hc₀_col ⟨proj a, hLU₀_eq a ha⟩ ⟨proj c, hLU₀_eq c hc⟩ (fun h => hne' (congrArg Subtype.val h)) hmeet' heq
  obtain ⟨d₀, hd₀⟩ := hd₀_ex
  -- Step 2: Color K_{C₀} with m colors (m = c₀ - 1 if Even c₀, m = c₀ if Odd c₀) AND construct M = M_cross ∪ M_C!
  let m := if Even c₀ then c₀ - 1 else c₀
  have hm_ge_q₀ : q₀ ≤ m := by dsimp only [m]; split_ifs <;> omega
  have hm_add_c₀ : m + c₀ ≤ n - 1 := by dsimp only [m]; split_ifs <;> omega
  have hm_pos : 0 < m := by dsimp only [m]; split_ifs <;> omega
  let eC : {y : Fin n // y ∈ C₀} ≃ Fin c₀ := Fintype.equivFinOfCardEq (by simp [c₀])
  let eU₀ : {w : Fin n // w ∈ U₀} ≃ Fin u₀ := Fintype.equivFinOfCardEq (by simp [u₀])
  let K_C := F.filter (fun a => a ⊆ C₀)
  let K_CU := F.filter (fun a => (a ∩ C₀).Nonempty ∧ (a ∩ U₀).Nonempty)
  -- Helper: every a ∈ F is in F₀, K_C, or K_CU (pairwise disjoint)!
  have hF_part : ∀ a ∈ F, a ∈ F₀ ∨ a ∈ K_C ∨ a ∈ K_CU := by
    intro a haF
    by_cases hdisj : Disjoint a C₀
    · exact Or.inl (Finset.mem_filter.mpr ⟨haF, hdisj⟩)
    · obtain ⟨hacard, haB⟩ := hF_meet_C₀ a haF hdisj
      have haU : a ⊆ U := fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp haB hw)
      by_cases hsub : a ⊆ C₀
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨haF, hsub⟩))
      · obtain ⟨w, hwa, hwC⟩ : ∃ w ∈ a, w ∉ C₀ := by by_contra hall; push Not at hall; exact hsub hall
        exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨haF, Finset.not_disjoint_iff_nonempty_inter.mp hdisj,
          ⟨w, Finset.mem_inter.mpr ⟨hwa, Finset.mem_sdiff.mpr ⟨haU hwa, hwC⟩⟩⟩⟩))
  -- Explicit 1-factorization color function on Fin c₀ × Fin c₀ (symmetric for i ≠ j)!
  let colK (i j : Fin c₀) : Fin m :=
    if h : Even c₀ then
      if i.val = c₀ - 1 then ⟨(2 * j.val) % m, Nat.mod_lt _ hm_pos⟩
      else if j.val = c₀ - 1 then ⟨(2 * i.val) % m, Nat.mod_lt _ hm_pos⟩
      else ⟨(i.val + j.val) % m, Nat.mod_lt _ hm_pos⟩
    else ⟨(i.val + j.val) % m, Nat.mod_lt _ hm_pos⟩
  have hcolK_symm : ∀ i j : Fin c₀, colK i j = colK j i := by
    intro i j; dsimp only [colK]
    split_ifs with h1 h2 h3
    · rw [h2, h3]
    · rfl
    · rfl
    · congr 1; simp [add_comm]
    · congr 1; simp [add_comm]
  have hcolK_inj : ∀ i j₁ j₂ : Fin c₀, i ≠ j₁ → i ≠ j₂ → colK i j₁ = colK i j₂ → j₁ = j₂ := by
    have hmod_lt2 : ∀ a b : ℕ, a < 2 * m → b < 2 * m → a % m = b % m → a = b ∨ a = b + m ∨ b = a + m := by
      intro a b ha hb hmod
      by_cases ha' : a < m <;> by_cases hb' : b < m
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod; omega
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    intro i j₁ j₂ hi1 hi2 heq
    have hv := congrArg Fin.val heq
    dsimp only [colK] at hv
    by_cases hev : Even c₀
    · have hm_eq : m = c₀ - 1 := by dsimp only [m]; rw [if_pos hev]
      have hm_odd : m % 2 = 1 := by obtain ⟨k, hk⟩ := hev; omega
      simp only [dif_pos hev] at hv
      by_cases hi : i.val = c₀ - 1
      · simp only [if_pos hi] at hv
        have hj1_lt : j₁.val < m := by have := j₁.isLt; have : j₁.val ≠ c₀ - 1 := fun h => hi1 (Fin.ext (by omega)); omega
        have hj2_lt : j₂.val < m := by have := j₂.isLt; have : j₂.val ≠ c₀ - 1 := fun h => hi2 (Fin.ext (by omega)); omega
        have h1 := hmod_lt2 (2 * j₁.val) (2 * j₂.val) (by omega) (by omega) hv
        exact Fin.ext (by omega)
      · simp only [if_neg hi] at hv
        have hi_lt : i.val < m := by have := i.isLt; omega
        by_cases hj1 : j₁.val = c₀ - 1 <;> by_cases hj2 : j₂.val = c₀ - 1
        · exact Fin.ext (by omega)
        · simp only [if_pos hj1, if_neg hj2] at hv
          have hj2_lt : j₂.val < m := by have := j₂.isLt; omega
          have h1 := hmod_lt2 (2 * i.val) (i.val + j₂.val) (by omega) (by omega) hv
          exact (hi2 (Fin.ext (by omega))).elim
        · simp only [if_neg hj1, if_pos hj2] at hv
          have hj1_lt : j₁.val < m := by have := j₁.isLt; omega
          have h1 := hmod_lt2 (i.val + j₁.val) (2 * i.val) (by omega) (by omega) hv
          exact (hi1 (Fin.ext (by omega))).elim
        · simp only [if_neg hj1, if_neg hj2] at hv
          have hj1_lt : j₁.val < m := by have := j₁.isLt; omega
          have hj2_lt : j₂.val < m := by have := j₂.isLt; omega
          have h1 := hmod_lt2 (i.val + j₁.val) (i.val + j₂.val) (by omega) (by omega) hv
          exact Fin.ext (by omega)
    · have hm_eq : m = c₀ := by dsimp only [m]; rw [if_neg hev]
      simp only [dif_neg hev] at hv
      have hi_lt : i.val < m := by have := i.isLt; omega
      have hj1_lt : j₁.val < m := by have := j₁.isLt; omega
      have hj2_lt : j₂.val < m := by have := j₂.isLt; omega
      have h1 := hmod_lt2 (i.val + j₁.val) (i.val + j₂.val) (by omega) (by omega) hv
      exact Fin.ext (by omega)
  -- Define d_K on K_C using colK!
  let dK (a : Finset (Fin n)) : Fin m :=
    if h : ∃ y₁ ∈ C₀, ∃ y₂ ∈ C₀, y₁ ≠ y₂ ∧ a = {y₁, y₂} then
      colK (eC ⟨h.choose, h.choose_spec.1⟩) (eC ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
    else ⟨0, hm_pos⟩
  have hdK_pair : ∀ y₁ (hy₁ : y₁ ∈ C₀) y₂ (hy₂ : y₂ ∈ C₀), y₁ ≠ y₂ →
      dK ({y₁, y₂} : Finset (Fin n)) = colK (eC ⟨y₁, hy₁⟩) (eC ⟨y₂, hy₂⟩) := by
    intro y₁ hy₁ y₂ hy₂ hne
    have hex : ∃ z₁ ∈ C₀, ∃ z₂ ∈ C₀, z₁ ≠ z₂ ∧ ({y₁, y₂} : Finset (Fin n)) = {z₁, z₂} :=
      ⟨y₁, hy₁, y₂, hy₂, hne, rfl⟩
    unfold dK; rw [dif_pos hex]
    set z₁ := hex.choose
    set z₂ := hex.choose_spec.2.choose
    have heq := hex.choose_spec.2.choose_spec.2.2
    have hz1_in : z₁ ∈ ({y₁, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
    have hz2_in : z₂ ∈ ({y₁, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1_in hz2_in
    have hz12 := hex.choose_spec.2.choose_spec.2.1
    rcases hz1_in with h1 | h1 <;> rcases hz2_in with h2 | h2
    · exact (hz12 (h1.trans h2.symm)).elim
    · congr 1 <;> apply congrArg eC <;> exact Subtype.ext (by assumption)
    · rw [hcolK_symm]; congr 1 <;> apply congrArg eC <;> exact Subtype.ext (by assumption)
    · exact (hz12 (h1.trans h2.symm)).elim
  have hdK_proper : ∀ a ∈ K_C, ∀ c ∈ K_C, a ≠ c → (a ∩ c).Nonempty → dK a ≠ dK c := by
    intro a ha c hc hne hmeet
    obtain ⟨haF, haC⟩ := Finset.mem_filter.mp ha
    obtain ⟨hcF, hcC⟩ := Finset.mem_filter.mp hc
    have ha2 : a.card = 2 := (hF_meet_C₀ a haF (Finset.not_disjoint_iff_nonempty_inter.mpr
      (by rw [Finset.inter_eq_left.mpr haC]; exact Finset.card_pos.mp (by have := (Finset.mem_filter.mp haF).2; exact lt_of_lt_of_le (by omega) (this.trans (Finset.card_le_card Finset.inter_subset_left)))))).1
    have hc2 : c.card = 2 := (hF_meet_C₀ c hcF (Finset.not_disjoint_iff_nonempty_inter.mpr
      (by rw [Finset.inter_eq_left.mpr hcC]; exact Finset.card_pos.mp (by have := (Finset.mem_filter.mp hcF).2; exact lt_of_lt_of_le (by omega) (this.trans (Finset.card_le_card Finset.inter_subset_left)))))).1
    obtain ⟨y, hy⟩ := hmeet
    obtain ⟨hya, hyc⟩ := Finset.mem_inter.mp hy
    obtain ⟨z₁, hz₁⟩ := Finset.card_eq_one.mp (show (a.erase y).card = 1 by rw [Finset.card_erase_of_mem hya, ha2])
    obtain ⟨z₂, hz₂⟩ := Finset.card_eq_one.mp (show (c.erase y).card = 1 by rw [Finset.card_erase_of_mem hyc, hc2])
    have hz1m := Finset.mem_erase.mp (hz₁.symm ▸ Finset.mem_singleton_self z₁)
    have hz2m := Finset.mem_erase.mp (hz₂.symm ▸ Finset.mem_singleton_self z₂)
    have haeq : a = {y, z₁} := by
      have hsub : ({y, z₁} : Finset (Fin n)) ⊆ a := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hya; exact hz1m.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hz1m.1.symm, ha2])).symm
    have hceq : c = {y, z₂} := by
      have hsub : ({y, z₂} : Finset (Fin n)) ⊆ c := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hyc; exact hz2m.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hz2m.1.symm, hc2])).symm
    have hz12 : z₁ ≠ z₂ := fun h => hne (haeq.trans ((congrArg (fun t => ({y, t} : Finset (Fin n))) h).trans hceq.symm))
    rw [haeq, hceq, hdK_pair y (haC hya) z₁ (haC hz1m.2) hz1m.1.symm,
        hdK_pair y (hcC hyc) z₂ (hcC hz2m.2) hz2m.1.symm]
    intro heq
    have := hcolK_inj (eC ⟨y, haC hya⟩) (eC ⟨z₁, haC hz1m.2⟩) (eC ⟨z₂, hcC hz2m.2⟩)
      (fun h => hz1m.1.symm (congrArg Subtype.val (eC.injective h)))
      (fun h => hz2m.1.symm (congrArg Subtype.val (eC.injective h))) heq
    exact hz12 (congrArg Subtype.val (eC.injective this))
  -- Step 3: Color K_CU with c₀ fresh colors `{m, ..., m + c₀ - 1}` via König on C₀ × U₀!
  obtain ⟨cCU, hcCUL, hcCUR⟩ := E19AsympBlock.bipartite_edge_coloring (C₀ ×ˢ U₀) c₀
    (fun y => by
      have hsub : row (C₀ ×ˢ U₀) y ⊆ U₀.image (fun w => (y, w)) := fun e he => by
        obtain ⟨heP, hey⟩ := Finset.mem_filter.mp he
        exact Finset.mem_image.mpr ⟨e.2, (Finset.mem_product.mp heP).2, Prod.ext hey.symm rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_lt hu₀_lt_c₀)))
    (fun w => by
      have hsub : col (C₀ ×ˢ U₀) w ⊆ C₀.image (fun y => (y, w)) := fun e he => by
        obtain ⟨heP, hew⟩ := Finset.mem_filter.mp he
        exact Finset.mem_image.mpr ⟨e.1, (Finset.mem_product.mp heP).1, Prod.ext rfl hew.symm⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le)
  -- Combine d on F = F₀ ⊔ K_C ⊔ K_CU into Fin (n - 1)!
  let zero' : Fin (n - 1) := ⟨0, by omega⟩
  let d (a : Finset (Fin n)) : Fin (n - 1) :=
    if a ∈ F₀ then ⟨(d₀ a).val, by have := (d₀ a).isLt; omega⟩
    else if a ∈ K_C then ⟨(dK a).val, by have := (dK a).isLt; omega⟩
    else if h : ∃ y ∈ C₀, ∃ w ∈ U₀, a = {y, w} then
      ⟨m + (cCU ⟨(h.choose, h.choose_spec.2.choose), Finset.mem_product.mpr ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1⟩⟩).val,
        by have := (cCU ⟨(h.choose, h.choose_spec.2.choose), Finset.mem_product.mpr ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1⟩⟩).isLt; omega⟩
    else zero'
  have hd_F0 : ∀ a ∈ F₀, d a = ⟨(d₀ a).val, by have := (d₀ a).isLt; omega⟩ := fun a ha => by simp [d, ha]
  have hd_KC : ∀ a ∈ K_C, d a = ⟨(dK a).val, by have := (dK a).isLt; omega⟩ := by
    intro a ha
    have hn0 : a ∉ F₀ := fun h => by
      have hdisj := (Finset.mem_filter.mp h).2
      have haC := (Finset.mem_filter.mp ha).2
      have haF := (Finset.mem_filter.mp ha).1
      have h2 := (Finset.mem_filter.mp haF).2
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < a.card by exact lt_of_lt_of_le (by omega) (h2.trans (Finset.card_le_card Finset.inter_subset_left)))
      exact Finset.disjoint_left.mp hdisj hw (haC hw)
    simp [d, hn0, ha]
  have hd_KCU : ∀ y (hy : y ∈ C₀) w (hw : w ∈ U₀),
      d ({y, w} : Finset (Fin n)) = ⟨m + (cCU ⟨(y, w), Finset.mem_product.mpr ⟨hy, hw⟩⟩).val,
        by have := (cCU ⟨(y, w), Finset.mem_product.mpr ⟨hy, hw⟩⟩).isLt; omega⟩ := by
    intro y hy w hw
    have hn0 : ({y, w} : Finset (Fin n)) ∉ F₀ := fun h =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 (Finset.mem_insert_self _ _) hy
    have hnC : ({y, w} : Finset (Fin n)) ∉ K_C := fun h =>
      (Finset.mem_sdiff.mp hw).2 ((Finset.mem_filter.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hex : ∃ y' ∈ C₀, ∃ w' ∈ U₀, ({y, w} : Finset (Fin n)) = {y', w'} := ⟨y, hy, w, hw, rfl⟩
    unfold d; rw [if_neg hn0, if_neg hnC, dif_pos hex]
    set y' := hex.choose
    set w' := hex.choose_spec.2.choose
    have hy' : y' ∈ C₀ := hex.choose_spec.1
    have hw' : w' ∈ U₀ := hex.choose_spec.2.choose_spec.1
    have heq : ({y, w} : Finset (Fin n)) = {y', w'} := hex.choose_spec.2.choose_spec.2
    have h1 : y' ∈ ({y, w} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
    have h2 : w' ∈ ({y, w} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hy_eq : y' = y := h1.resolve_right (fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hy'))
    have hw_eq : w' = w := h2.resolve_left (fun h => (Finset.mem_sdiff.mp hw').2 (h.symm ▸ hy))
    have hp : (⟨(y', w'), Finset.mem_product.mpr ⟨hy', hw'⟩⟩ : ↥(C₀ ×ˢ U₀)) =
        ⟨(y, w), Finset.mem_product.mpr ⟨hy, hw⟩⟩ := Subtype.ext (Prod.ext hy_eq hw_eq)
    apply Fin.ext; dsimp only; rw [hp]
  have hd_proper : ∀ a ∈ F, ∀ c ∈ F, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
    intro a ha c hc hne hmeet
    have hKCU_pair : ∀ x ∈ K_CU, ∃ y ∈ C₀, ∃ w ∈ U₀, x = {y, w} := by
      intro x hx
      obtain ⟨hxF, ⟨y, hy⟩, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyx, hyC⟩ := Finset.mem_inter.mp hy
      obtain ⟨hwx, hwU₀⟩ := Finset.mem_inter.mp hw
      have hx2 := (hF_meet_C₀ x hxF (Finset.not_disjoint_iff.mpr ⟨y, hyx, hyC⟩)).1
      have hyw : y ≠ w := fun h => (Finset.mem_sdiff.mp hwU₀).2 (h ▸ hyC)
      have hsub : ({y, w} : Finset (Fin n)) ⊆ x := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hyx; exact hwx
      exact ⟨y, hyC, w, hwU₀, (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyw, hx2])).symm⟩
    rcases hF_part a ha with ha0 | haC | haCU <;> rcases hF_part c hc with hc0 | hcC | hcCU
    · rw [hd_F0 a ha0, hd_F0 c hc0]
      intro h; exact hd₀ a ha0 c hc0 hne hmeet (Fin.ext (congrArg (fun t : Fin (n - 1) => t.val) h))
    · obtain ⟨w, hw⟩ := hmeet
      exact (Finset.disjoint_left.mp (Finset.mem_filter.mp ha0).2 (Finset.mem_inter.mp hw).1 ((Finset.mem_filter.mp hcC).2 (Finset.mem_inter.mp hw).2)).elim
    · obtain ⟨y, hy, w, hw, rfl⟩ := hKCU_pair c hcCU
      rw [hd_F0 a ha0, hd_KCU y hy w hw]
      intro h; have hv := congrArg Fin.val h; change (d₀ a).val = m + _ at hv; have := (d₀ a).isLt; omega
    · obtain ⟨w, hw⟩ := hmeet
      exact (Finset.disjoint_left.mp (Finset.mem_filter.mp hc0).2 (Finset.mem_inter.mp hw).2 ((Finset.mem_filter.mp haC).2 (Finset.mem_inter.mp hw).1)).elim
    · rw [hd_KC a haC, hd_KC c hcC]
      intro h; exact hdK_proper a haC c hcC hne hmeet (Fin.ext (congrArg (fun t : Fin (n - 1) => t.val) h))
    · obtain ⟨y, hy, w, hw, rfl⟩ := hKCU_pair c hcCU
      rw [hd_KC a haC, hd_KCU y hy w hw]
      intro h; have hv := congrArg Fin.val h; change (dK a).val = m + _ at hv; have := (dK a).isLt; omega
    · obtain ⟨y, hy, w, hw, rfl⟩ := hKCU_pair a haCU
      rw [hd_KCU y hy w hw, hd_F0 c hc0]
      intro h; have hv := congrArg Fin.val h; change m + _ = (d₀ c).val at hv; have := (d₀ c).isLt; omega
    · obtain ⟨y, hy, w, hw, rfl⟩ := hKCU_pair a haCU
      rw [hd_KCU y hy w hw, hd_KC c hcC]
      intro h; have hv := congrArg Fin.val h; change m + _ = (dK c).val at hv; have := (dK c).isLt; omega
    · obtain ⟨y₁, hy₁, w₁, hw₁, rfl⟩ := hKCU_pair a haCU
      obtain ⟨y₂, hy₂, w₂, hw₂, rfl⟩ := hKCU_pair c hcCU
      rw [hd_KCU y₁ hy₁ w₁ hw₁, hd_KCU y₂ hy₂ w₂ hw₂]
      intro h; have hv := congrArg (fun t : Fin (n - 1) => t.val) h; dsimp only at hv
      have hc_eq : cCU ⟨(y₁, w₁), Finset.mem_product.mpr ⟨hy₁, hw₁⟩⟩ = cCU ⟨(y₂, w₂), Finset.mem_product.mpr ⟨hy₂, hw₂⟩⟩ :=
        Fin.ext (by omega)
      have hpne : (⟨(y₁, w₁), Finset.mem_product.mpr ⟨hy₁, hw₁⟩⟩ : ↥(C₀ ×ˢ U₀)) ≠
          ⟨(y₂, w₂), Finset.mem_product.mpr ⟨hy₂, hw₂⟩⟩ := fun hp => by
        rcases Prod.mk.inj (congrArg Subtype.val hp) with ⟨rfl, rfl⟩; exact hne rfl
      obtain ⟨z, hz⟩ := hmeet
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h' | h'
      · exact hcCUL _ _ hpne h' hc_eq
      · exact (Finset.mem_sdiff.mp hw₂).2 (h' ▸ hy₁)
      · exact (Finset.mem_sdiff.mp hw₁).2 (h'.symm ▸ hy₂)
      · exact hcCUR _ _ hpne h' hc_eq
  -- Step 4: Construct the explicit reserved matching M = M_cross ∪ M_C!
  -- Index map V_cross_fn : Fin u₀ → Fin c₀ (injective):
  -- If Even c₀: V_cross_fn(k) = k (M_C = ∅).
  -- If Odd c₀: pairs of color k* = c₀ - 1 are {t, c₀ - 1 - t} for 0 ≤ t < (c₀ - 1)/2, with i* = (c₀ - 1)/2!
  --   Let p = u₀ / 2!
  --   V_cross_fn maps:
  --     k < p → k
  --     p ≤ k < 2*p → c₀ - 1 - (k - p)
  --     k = 2*p (only when Odd u₀) → (c₀ - 1) / 2!
  --   And M_C = {{eC.symm t, eC.symm (c₀ - 1 - t)} : p ≤ t < (c₀ - 1) / 2}!
  let p := u₀ / 2
  let vidx (k : Fin u₀) : Fin c₀ :=
    if Even c₀ then ⟨k.val, k.isLt.trans hu₀_lt_c₀⟩
    else if k.val < p then ⟨k.val, k.isLt.trans hu₀_lt_c₀⟩
    else if k.val < 2 * p then ⟨c₀ - 1 - (k.val - p), by omega⟩
    else ⟨(c₀ - 1) / 2, by omega⟩
  have hvidx_inj : Function.Injective vidx := by
    intro k₁ k₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [vidx] at hv
    by_cases hev : Even c₀
    · simp only [if_pos hev] at hv; exact Fin.ext hv
    · simp only [if_neg hev] at hv
      have hp_le : 2 * p ≤ u₀ := by dsimp only [p]; omega
      have hodd_c : c₀ % 2 = 1 := by by_contra h; exact hev ⟨c₀ / 2, by omega⟩
      have h1lt := k₁.isLt; have h2lt := k₂.isLt
      split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
  let M_cross : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin u₀)).image (fun k => ({(eC.symm (vidx k)).1, (eU₀.symm k).1} : Finset (Fin n)))
  let T_C : Finset ℕ := (Finset.range ((c₀ - 1) / 2)).filter (fun t => p ≤ t)
  let M_C : Finset (Finset (Fin n)) :=
    if Even c₀ then ∅
    else T_C.attach.image (fun t =>
      ({(eC.symm ⟨t.1, by have := (Finset.mem_range.mp (Finset.mem_filter.mp t.2).1); omega⟩).1,
        (eC.symm ⟨c₀ - 1 - t.1, by have := (Finset.mem_range.mp (Finset.mem_filter.mp t.2).1); omega⟩).1} : Finset (Fin n)))
  let M := M_cross ∪ M_C
  have hM_sub_F : M ⊆ F := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      have hyC := (eC.symm (vidx k)).2
      have hwU₀ := (eU₀.symm k).2
      have hne : (eU₀.symm k).1 ≠ (eC.symm (vidx k)).1 := fun h => (Finset.mem_sdiff.mp hwU₀).2 (h ▸ hyC)
      exact (Finset.mem_filter.mp (hC₀_pair _ hyC _ (Finset.mem_sdiff.mp hwU₀).1 hne)).1
    · dsimp only [M_C] at h2; split_ifs at h2 with hev
      · exact (Finset.notMem_empty _ h2).elim
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
        have ht := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1
        have hodd_c : c₀ % 2 = 1 := by by_contra h; exact hev ⟨c₀ / 2, by omega⟩
        have hne : (eC.symm ⟨c₀ - 1 - t.1, by omega⟩).1 ≠ (eC.symm ⟨t.1, by omega⟩).1 := fun h => by
          have := congrArg Fin.val (eC.symm.injective (Subtype.ext h)); dsimp at this; omega
        exact (Finset.mem_filter.mp (hC₀_pair _ (eC.symm _).2 _ (hC₀_sub_U (eC.symm _).2) hne)).1
  have hMd : ∀ a ∈ M, Disjoint a B := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      refine Finset.disjoint_left.mpr fun x hx hxB => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_U_iff.mp (hC₀_sub_U (eC.symm (vidx k)).2) hxB
      · exact mem_U_iff.mp (Finset.mem_sdiff.mp (eU₀.symm k).2).1 hxB
    · dsimp only [M_C] at h2; split_ifs at h2
      · exact (Finset.notMem_empty _ h2).elim
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
        refine Finset.disjoint_left.mpr fun x hx hxB => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_U_iff.mp (hC₀_sub_U (eC.symm _).2) hxB
  have hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    -- Helper: index of any vertex in C₀ covered by M_cross vs M_C is disjoint!
    have hvidx_disj_TC : ¬ Even c₀ → ∀ k : Fin u₀, ∀ t ∈ T_C, (vidx k).val ≠ t ∧ (vidx k).val ≠ c₀ - 1 - t := by
      intro hodd k t ht
      obtain ⟨htr, htp⟩ := Finset.mem_filter.mp ht
      have htl := Finset.mem_range.mp htr
      have hodd_c : c₀ % 2 = 1 := by by_contra h; exact hodd ⟨c₀ / 2, by omega⟩
      dsimp only [vidx]; simp only [if_neg hodd]; split_ifs <;> (dsimp only; omega)
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun x hxa hxc => ?_
    dsimp only [id] at hxa hxc
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hc with hc1 | hc2
    · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hc1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxc
      rcases hxa with rfl | rfl <;> rcases hxc with h' | h'
      · have hk := hvidx_inj (eC.symm.injective (Subtype.ext h')); exact hne (by rw [hk])
      · exact (Finset.mem_sdiff.mp (eU₀.symm k₂).2).2 (h' ▸ (eC.symm (vidx k₁)).2)
      · exact (Finset.mem_sdiff.mp (eU₀.symm k₁).2).2 (h'.symm ▸ (eC.symm (vidx k₂)).2)
      · have hk := eU₀.symm.injective (Subtype.ext h'); exact hne (by rw [hk])
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha1
      dsimp only [M_C] at hc2; split_ifs at hc2 with hev
      · exact Finset.notMem_empty _ hc2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc2
        have hd' := hvidx_disj_TC hev k t.1 t.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxc
        rcases hxa with rfl | rfl <;> rcases hxc with h' | h'
        · exact hd'.1 (congrArg Fin.val (eC.symm.injective (Subtype.ext h')))
        · exact hd'.2 (congrArg Fin.val (eC.symm.injective (Subtype.ext h')))
        · exact (Finset.mem_sdiff.mp (eU₀.symm k).2).2 (h'.symm ▸ (eC.symm _).2)
        · exact (Finset.mem_sdiff.mp (eU₀.symm k).2).2 (h'.symm ▸ (eC.symm _).2)
    · dsimp only [M_C] at ha2; split_ifs at ha2 with hev
      · exact Finset.notMem_empty _ ha2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha2
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc1
        have hd' := hvidx_disj_TC hev k t.1 t.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxc
        rcases hxa with rfl | rfl <;> rcases hxc with h' | h'
        · exact hd'.1 (congrArg Fin.val (eC.symm.injective (Subtype.ext h'.symm)))
        · exact (Finset.mem_sdiff.mp (eU₀.symm k).2).2 (h' ▸ (eC.symm _).2)
        · exact hd'.2 (congrArg Fin.val (eC.symm.injective (Subtype.ext h'.symm)))
        · exact (Finset.mem_sdiff.mp (eU₀.symm k).2).2 (h' ▸ (eC.symm _).2)
    · dsimp only [M_C] at ha2 hc2; split_ifs at ha2 hc2 with hev
      · exact Finset.notMem_empty _ ha2
      · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha2
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hc2
        have ht1 := Finset.mem_range.mp (Finset.mem_filter.mp t₁.2).1
        have ht2 := Finset.mem_range.mp (Finset.mem_filter.mp t₂.2).1
        have hodd_c : c₀ % 2 = 1 := by by_contra h; exact hev ⟨c₀ / 2, by omega⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxc
        have heq_t : t₁.1 = t₂.1 := by
          rcases hxa with rfl | rfl <;> rcases hxc with h' | h'
          · exact congrArg Fin.val (eC.symm.injective (Subtype.ext h'))
          · have := congrArg Fin.val (eC.symm.injective (Subtype.ext h')); dsimp at this; omega
          · have := congrArg Fin.val (eC.symm.injective (Subtype.ext h')); dsimp at this; omega
          · have := congrArg Fin.val (eC.symm.injective (Subtype.ext h')); dsimp at this; omega
        have ht_eq : t₁ = t₂ := Subtype.ext heq_t
        exact hne (by rw [ht_eq])
  -- Step 5: Verify list sizes! Every e ∈ G has |lists e| ≥ b - 1, and if e.1 ∈ B0 or e.2 ∈ D0, |lists e| ≥ b!
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
  have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
  have hR_le_T : ∀ v, (R v).card ≤ (T_of F v).card := fun v =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hR_dec : ∀ y ∈ U, y ∈ Vcov M → (R y).card ≤ (T_of F y).card - 1 := by
    intro y _ hyM
    obtain ⟨a, haM, hya⟩ := mem_Vcov_iff.mp hyM
    have haT : a ∈ T_of F y := Finset.mem_filter.mpr ⟨hM_sub_F haM, hya⟩
    have hsub : R y ⊆ (T_of F y).erase a := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 (h ▸ haM),
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1, (Finset.mem_filter.mp hc).2⟩⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem haT])
  have hU₀_cov : U₀ ⊆ Vcov M := by
    intro w hw
    let k := eU₀ ⟨w, hw⟩
    refine mem_Vcov_iff.mpr ⟨{(eC.symm (vidx k)).1, (eU₀.symm k).1},
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩), ?_⟩
    have : (eU₀.symm k).1 = w := by simp [k]
    rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  -- Crucial: for EVERY x ∈ B and EVERY y ∈ C₀, |d(R(x)) ∪ d(R(y))| ≤ U.card - 1!
  have hC₀_used_le : ∀ x ∈ B, ∀ y ∈ C₀, ((R x).image d ∪ (R y).image d).card ≤ U.card - 1 := by
    intro x hxB y hyC
    -- Every color in (R x).image d has val < q₀!
    have hRx_lt : ∀ col ∈ (R x).image d, col.val < q₀ := by
      intro col hcol
      obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp hcol
      have haF := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haR).1).1
      have hxa := (Finset.mem_filter.mp haR).2
      have ha_disjC : Disjoint a C₀ := by
        by_contra hnd
        exact Finset.disjoint_left.mp (hF_meet_C₀ a haF hnd).2 hxa hxB
      have ha0 : a ∈ F₀ := Finset.mem_filter.mpr ⟨haF, ha_disjC⟩
      rw [hd_F0 a ha0]; exact (d₀ a).isLt
    -- Colors of K_C \ M incident to y!
    let iy := eC ⟨y, hyC⟩
    let colsK_at_y : Finset (Fin (n - 1)) :=
      ((Finset.univ : Finset (Fin c₀)).erase iy).filter (fun j => ({y, (eC.symm j).1} : Finset (Fin n)) ∉ M_C)
        |>.image (fun j => (⟨(colK iy j).val, by have := (colK iy j).isLt; omega⟩ : Fin (n - 1)))
    have hcolsK_sub : colsK_at_y ⊆ (R y).image d := by
      intro col hcol
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hcol
      obtain ⟨hjer, hjnotM⟩ := Finset.mem_filter.mp hj
      have hjne : j ≠ iy := (Finset.mem_erase.mp hjer).1
      have hwy : (eC.symm j).1 ≠ y := fun h => hjne (by rw [← eC.apply_symm_apply j]; exact congrArg eC (Subtype.ext h))
      have hpF : ({y, (eC.symm j).1} : Finset (Fin n)) ∈ F :=
        (Finset.mem_filter.mp (hC₀_pair y hyC (eC.symm j).1 (hC₀_sub_U (eC.symm j).2) hwy)).1
      have hpKC : ({y, (eC.symm j).1} : Finset (Fin n)) ∈ K_C :=
        Finset.mem_filter.mpr ⟨hpF, fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact hyC; exact (eC.symm j).2⟩
      have hpnotM : ({y, (eC.symm j).1} : Finset (Fin n)) ∉ M := by
        intro hM; rcases Finset.mem_union.mp hM with h1 | h2
        · obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h1
          have hw_in : (eU₀.symm k).1 ∈ ({y, (eC.symm j).1} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with h' | h'
          · exact (Finset.mem_sdiff.mp (eU₀.symm k).2).2 (h' ▸ hyC)
          · exact (Finset.mem_sdiff.mp (eU₀.symm k).2).2 (h' ▸ (eC.symm j).2)
        · exact hjnotM h2
      refine Finset.mem_image.mpr ⟨{y, (eC.symm j).1},
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpF, hpnotM⟩, Finset.mem_insert_self _ _⟩, ?_⟩
      rw [hd_KC _ hpKC]; apply Fin.ext; dsimp only
      rw [hdK_pair y hyC (eC.symm j).1 (eC.symm j).2 hwy.symm]; simp [iy]
    by_cases hev : Even c₀
    · -- Even c₀: M_C = ∅, colsK_at_y covers ALL of {0..m-1} ⊇ {0..q₀-1}!
      -- So (R x).image d ⊆ (R y).image d!
      have hcolsK_card : colsK_at_y.card = m := by
        have hMC0 : M_C = ∅ := by dsimp only [M_C]; rw [if_pos hev]
        have hf_eq : ((Finset.univ : Finset (Fin c₀)).erase iy).filter (fun j => ({y, (eC.symm j).1} : Finset (Fin n)) ∉ M_C) =
            (Finset.univ : Finset (Fin c₀)).erase iy := by simp [hMC0]
        dsimp only [colsK_at_y]; rw [hf_eq]
        have hinj : Set.InjOn (fun j : Fin c₀ => (⟨(colK iy j).val, by have := (colK iy j).isLt; omega⟩ : Fin (n - 1)))
            (((Finset.univ : Finset (Fin c₀)).erase iy) : Set (Fin c₀)) := fun j₁ h₁ j₂ h₂ heq =>
          hcolK_inj iy j₁ j₂ (Finset.mem_erase.mp h₁).1.symm (Finset.mem_erase.mp h₂).1.symm
            (Fin.ext (congrArg (fun t : Fin (n - 1) => t.val) heq))
        rw [Finset.card_image_of_injOn hinj]
        rw [Finset.card_erase_of_mem (Finset.mem_univ iy), Finset.card_univ, Fintype.card_fin]
        dsimp only [m]; rw [if_pos hev]
      have hcolsK_eq : colsK_at_y = Finset.univ.filter (fun col : Fin (n - 1) => col.val < m) := by
        refine Finset.eq_of_subset_of_card_le (fun col hcol => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (colK iy j).isLt⟩) ?_
        have hcard_m : (Finset.univ.filter (fun col : Fin (n - 1) => col.val < m)).card = m := by
          have hbij : (Finset.univ.filter (fun col : Fin (n - 1) => col.val < m)).card = (Finset.univ : Finset (Fin m)).card :=
            Finset.card_bij
              (fun col h => (⟨col.val, (Finset.mem_filter.mp h).2⟩ : Fin m))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (congrArg (fun t : Fin m => t.val) heq))
              (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        rw [hcolsK_card, hcard_m]
      have hRx_sub_Ry : (R x).image d ⊆ (R y).image d := fun col hcol =>
        hcolsK_sub (hcolsK_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hRx_lt col hcol).trans_le hm_ge_q₀⟩)
      rw [Finset.union_eq_right.mpr hRx_sub_Ry]
      exact Finset.card_image_le.trans ((hR_le_T y).trans (deg_LU_u_le hlin hcov (hC₀_sub_U hyC)))
    · -- Odd c₀: m = c₀ ≥ q₀ + 1! Every edge in M_C has color c₀ - 1 ≥ q₀!
      -- So colsK_at_y misses AT MOST ONE color in {0..q₀-1}: namely (2 * iy.val) % c₀!
      -- AND if iy.val = (c₀ - 1) / 2, that missed color is c₀ - 1 ≥ q₀ (so 0 misses in {0..q₀-1})!
      -- Otherwise, y ∈ Vcov M (covered by M_cross or M_C!), so |R y| ≤ U.card - 2, and ≤ 1 miss gives ≤ U.card - 1!
      have hm_eq : m = c₀ := by dsimp only [m]; rw [if_neg hev]
      have hodd_c : c₀ % 2 = 1 := by by_contra h; exact hev ⟨c₀ / 2, by omega⟩
      have hcolK_odd : ∀ a b : Fin c₀, (colK a b).val = (a.val + b.val) % c₀ := fun a b => by
        dsimp only [colK]; rw [dif_neg hev]; dsimp only; rw [hm_eq]
      have hmiss_in_q0 : ∀ col : Fin (n - 1), col.val < q₀ → col.val ≠ (2 * iy.val) % c₀ → col ∈ colsK_at_y := by
        intro col hcol_lt hcol_ne
        let jval := (col.val + c₀ - iy.val) % c₀
        have hj_lt : jval < c₀ := Nat.mod_lt _ (by omega)
        let j : Fin c₀ := ⟨jval, hj_lt⟩
        have hcol_eq : (colK iy j).val = col.val := by
          rw [hcolK_odd]; dsimp only [j, jval]
          have hiy := iy.isLt
          have hcl : col.val < c₀ := by omega
          by_cases hle : iy.val ≤ col.val
          · have h1 : (col.val + c₀ - iy.val) % c₀ = col.val - iy.val := by
              rw [show col.val + c₀ - iy.val = (col.val - iy.val) + c₀ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show iy.val + (col.val - iy.val) = col.val by omega, Nat.mod_eq_of_lt hcl]
          · have h1 : (col.val + c₀ - iy.val) % c₀ = col.val + c₀ - iy.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show iy.val + (col.val + c₀ - iy.val) = col.val + c₀ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hcl]
        have hjne : j ≠ iy := fun h => by
          rw [h, hcolK_odd] at hcol_eq
          exact hcol_ne (by rw [← hcol_eq, show iy.val + iy.val = 2 * iy.val by omega])
        have hjnotMC : ({y, (eC.symm j).1} : Finset (Fin n)) ∉ M_C := by
          intro hMC
          dsimp only [M_C] at hMC; rw [if_neg hev] at hMC
          obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hMC
          have h1 : y ∈ ({(eC.symm ⟨t.1, _⟩).1, (eC.symm ⟨c₀ - 1 - t.1, _⟩).1} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
          have h2 : (eC.symm j).1 ∈ ({(eC.symm ⟨t.1, _⟩).1, (eC.symm ⟨c₀ - 1 - t.1, _⟩).1} : Finset (Fin n)) :=
            heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have hsum_eq : iy.val + j.val = c₀ - 1 := by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hjne (by rw [← eC.apply_symm_apply j]; exact congrArg eC (Subtype.ext (h2.trans h1.symm)))).elim
            · have hi' : iy.val = t.1 := by
                have := congrArg eC (Subtype.ext h1 : (⟨y, hyC⟩ : {v // v ∈ C₀}) = eC.symm ⟨t.1, _⟩)
                simpa [iy] using congrArg Fin.val this
              have hj' : j.val = c₀ - 1 - t.1 := congrArg Fin.val (eC.symm.injective (Subtype.ext h2))
              have ht := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1; omega
            · have hi' : iy.val = c₀ - 1 - t.1 := by
                have := congrArg eC (Subtype.ext h1 : (⟨y, hyC⟩ : {v // v ∈ C₀}) = eC.symm ⟨c₀ - 1 - t.1, _⟩)
                simpa [iy] using congrArg Fin.val this
              have hj' : j.val = t.1 := congrArg Fin.val (eC.symm.injective (Subtype.ext h2))
              have ht := Finset.mem_range.mp (Finset.mem_filter.mp t.2).1; omega
            · exact (hjne (by rw [← eC.apply_symm_apply j]; exact congrArg eC (Subtype.ext (h2.trans h1.symm)))).elim
          rw [hcolK_odd, hsum_eq, Nat.mod_eq_of_lt (by omega : c₀ - 1 < c₀)] at hcol_eq; omega
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩, hjnotMC⟩, Fin.ext hcol_eq⟩
      by_cases hmid : iy.val = (c₀ - 1) / 2
      · -- Missed color is (2 * iy.val) % c₀ = c₀ - 1 ≥ q₀, so ALL of (R x).image d ⊆ (R y).image d!
        have hRx_sub_Ry : (R x).image d ⊆ (R y).image d := fun col hcol =>
          hcolsK_sub (hmiss_in_q0 col (hRx_lt col hcol) (by
            have hlt := hRx_lt col hcol
            rw [hmid, show 2 * ((c₀ - 1) / 2) = c₀ - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega))
        rw [Finset.union_eq_right.mpr hRx_sub_Ry]
        exact Finset.card_image_le.trans ((hR_le_T y).trans (deg_LU_u_le hlin hcov (hC₀_sub_U hyC)))
      · -- iy.val ≠ (c₀ - 1) / 2: y IS covered by M (either M_cross or M_C), so |R y| ≤ u - 2!
        have hyM : y ∈ Vcov M := by
          have hy_lt := iy.isLt
          by_cases h1 : iy.val < p
          · let k : Fin u₀ := ⟨iy.val, by dsimp only [p] at h1; omega⟩
            refine mem_Vcov_iff.mpr ⟨{(eC.symm (vidx k)).1, (eU₀.symm k).1},
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩), ?_⟩
            have hv : vidx k = iy := Fin.ext (by dsimp only [vidx, k]; rw [if_neg hev, if_pos h1])
            rw [hv]; simp [iy]
          · by_cases h2 : iy.val < (c₀ - 1) / 2
            · let t : {t // t ∈ T_C} := ⟨iy.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, by omega⟩⟩
              refine mem_Vcov_iff.mpr ⟨{(eC.symm ⟨t.1, _⟩).1, (eC.symm ⟨c₀ - 1 - t.1, _⟩).1},
                Finset.mem_union_right _ (by dsimp only [M_C]; rw [if_neg hev]; exact Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩), ?_⟩
              have he : (eC.symm ⟨t.1, by omega⟩).1 = y := by
                have : (⟨t.1, by omega⟩ : Fin c₀) = iy := Fin.ext rfl
                rw [this]; simp [iy]
              rw [he]; exact Finset.mem_insert_self _ _
            · -- iy.val > (c₀ - 1) / 2! Let t0 = c₀ - 1 - iy.val < (c₀ - 1) / 2!
              let t0 := c₀ - 1 - iy.val
              by_cases ht0p : t0 < p
              · let k : Fin u₀ := ⟨p + t0, by dsimp only [p] at *; omega⟩
                refine mem_Vcov_iff.mpr ⟨{(eC.symm (vidx k)).1, (eU₀.symm k).1},
                  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩), ?_⟩
                have hv : vidx k = iy := Fin.ext (by
                  dsimp only [vidx, k]; rw [if_neg hev, if_neg (by omega), if_pos (by omega)]
                  dsimp only [t0]; omega)
                rw [hv]; simp [iy]
              · let t : {t // t ∈ T_C} := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [t0]; omega), by omega⟩⟩
                refine mem_Vcov_iff.mpr ⟨{(eC.symm ⟨t.1, _⟩).1, (eC.symm ⟨c₀ - 1 - t.1, _⟩).1},
                  Finset.mem_union_right _ (by dsimp only [M_C]; rw [if_neg hev]; exact Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩), ?_⟩
                have he : (eC.symm ⟨c₀ - 1 - t.1, by omega⟩).1 = y := by
                  have : (⟨c₀ - 1 - t.1, by omega⟩ : Fin c₀) = iy := Fin.ext (by dsimp only [t, t0]; omega)
                  rw [this]; simp [iy]
                rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hRy_le : (R y).card ≤ U.card - 2 := by
          have h1 := hR_dec y (hC₀_sub_U hyC) hyM
          have h2 : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov (hC₀_sub_U hyC); omega
        have hdiff_le1 : ((R x).image d \ (R y).image d).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun col₁ h₁ col₂ h₂ => ?_
          obtain ⟨h1x, h1y⟩ := Finset.mem_sdiff.mp h₁
          obtain ⟨h2x, h2y⟩ := Finset.mem_sdiff.mp h₂
          have h1eq : col₁.val = (2 * iy.val) % c₀ := by
            by_contra hne; exact h1y (hcolsK_sub (hmiss_in_q0 col₁ (hRx_lt col₁ h1x) hne))
          have h2eq : col₂.val = (2 * iy.val) % c₀ := by
            by_contra hne; exact h2y (hcolsK_sub (hmiss_in_q0 col₂ (hRx_lt col₂ h2x) hne))
          exact Fin.ext (h1eq.trans h2eq.symm)
        have hun : ((R x).image d ∪ (R y).image d).card ≤ ((R x).image d \ (R y).image d).card + ((R y).image d).card := by
          rw [← Finset.sdiff_union_self_eq_union]; exact Finset.card_union_le _ _
        have hRy_img : ((R y).image d).card ≤ U.card - 2 := Finset.card_image_le.trans hRy_le
        omega
  -- Now call color_grid_tierA with U_good = U!
  have hB0_lt : (B0_of F B).card + 1 ≤ B.card := by
    obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
    have hsub : B0_of F B ⊆ B.erase x₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hx).2; rw [h] at this; omega, (Finset.mem_filter.mp hx).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀B] at hc; omega
  obtain ⟨cG, hcGlist, hcG⟩ := color_grid_tierA B U G B.card (by omega) hGsub hub
    (B0_of F B) (Finset.filter_subset _ _) hB0_lt
    (fun x hx y hy => B0_complete_crossG hB hlin hcov hx hy)
    (fun x hx => by
      obtain ⟨hxB, hx0⟩ := Finset.mem_sdiff.mp hx
      have hpos : 1 ≤ (T_of F x).card := by by_contra hlt; exact hx0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
      have hrow := hrowG x hxB; omega)
    (fun y => (col_bound hGsub y).1)
    U (Finset.Subset.refl _) (fun _ hyU _ => hyU) (fun _ => by omega)
    zero' (fun e => Finset.univ \ ((R e.1).image d ∪ (R e.2).image d))
    (fun e he hcase => by
      have hxB := (Finset.mem_product.mp (hGsub he)).1
      have hyU := (Finset.mem_product.mp (hGsub he)).2
      rcases hcase with hx0 | hcol
      · have hl := lists_card_ge R d e
        have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp hx0).2; omega
        have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
        omega
      · by_cases hyC : e.2 ∈ C₀
        · have hu := hC₀_used_le e.1 hxB e.2 hyC
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
          rw [Finset.card_univ, Fintype.card_fin] at hs; omega
        · have hyU₀ : e.2 ∈ U₀ := Finset.mem_sdiff.mpr ⟨hyU, hyC⟩
          have hc := hcolG e.2 hyU
          have hTle : (T_of F e.2).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          have hTne : (T_of F e.2).card ≠ U.card - 1 := fun h => hyC (Finset.mem_filter.mpr ⟨hyU, by omega, h⟩)
          have hRy : (R e.2).card ≤ U.card - 3 := by have := hR_dec e.2 hyU (hU₀_cov hyU₀); omega
          have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
          have hl := lists_card_ge R d e; omega)
    (fun e he _ => by
      have hxB := (Finset.mem_product.mp (hGsub he)).1
      have hyU := (Finset.mem_product.mp (hGsub he)).2
      by_cases hyC : e.2 ∈ C₀
      · have hu := hC₀_used_le e.1 hxB e.2 hyC
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
        rw [Finset.card_univ, Fintype.card_fin] at hs; omega
      · have hyU₀ : e.2 ∈ U₀ := Finset.mem_sdiff.mpr ⟨hyU, hyC⟩
        have hRy : (R e.2).card ≤ U.card - 2 := by
          have h1 := hR_dec e.2 hyU (hU₀_cov hyU₀)
          have h2 : (T_of F e.2).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU; omega
        have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
        have hl := lists_card_ge R d e; omega)
    (fun e he => by
      have hxB := (Finset.mem_product.mp (hGsub he)).1
      have hyU := (Finset.mem_product.mp (hGsub he)).2
      have hl := lists_card_ge R d e
      have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
      have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (deg_LU_u_le hlin hcov hyU)
      omega)
  exact extend_from_coloring (by omega) L B hB hsize hlin M hM_sub_F hMd
    (fun a ha c hc hne => hMpd ha hc hne) d
    (fun a ha c hc hne hmeet => hd_proper a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
    cG (fun e he => (Finset.mem_sdiff.mp (hcGlist e he)).2) hcG

end E19PairwiseBCollision

/-! Part 3C: Theorem 4 (Sequential Hall + residual grid) and finite closure of `u ≤ 9` (`n ≤ 19`)
plus top bands `(10, 12), (10, 13), (11, 14), (12, 16)`. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

/-- For any proper coloring `d` of `F = LU(B)` and any color `col`, at most `|(U \ D0)| / 2`
vertices `x ∈ B` are incident to a block in `F \ M` of color `col`. -/
private lemma Bcov_card_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} {M : Finset (Finset (Fin n))}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B, ∀ c ∈ LU_of L B, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (col : Fin (n - 1)) :
    (B.filter (fun x => col ∈ ((LU_of L B \ M).filter (fun a => x ∈ a)).image d)).card ≤
      (U_of B \ D0_of (LU_of L B) B).card / 2 := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  let U1 := U \ D0_of F B
  let Fcol := (Fhit_of F B).filter (fun a => d a = col)
  have hdisj : (Fcol : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U1) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    have haF := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hcF := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    have hda := (Finset.mem_filter.mp ha).2
    have hdc := (Finset.mem_filter.mp hc).2
    exact hd a haF c hcF hne ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwa).1, (Finset.mem_inter.mp hwc).1⟩⟩
      (hda.trans hdc.symm)
  have h2Fcol : 2 * Fcol.card ≤ U1.card := by
    have hge2 : ∀ a ∈ Fcol, 2 ≤ (a ∩ U1).card := by
      intro a ha
      obtain ⟨haFh, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨haF, haB⟩ := Finset.mem_filter.mp haFh
      have hsub : a ∩ U ⊆ a ∩ U1 := fun y hy => by
        obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
        refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩⟩
        have h0 := (Finset.mem_filter.mp hyD).2
        have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
        omega
      exact (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
    calc 2 * Fcol.card = Fcol.sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ Fcol.sum (fun a => (a ∩ U1).card) := Finset.sum_le_sum hge2
      _ = (Fcol.biUnion (fun a => a ∩ U1)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U1.card := Finset.card_le_card (fun w hw => by
          obtain ⟨_, _, hwa⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp hwa).2)
  -- Inject B_col into Fcol!
  let Bcol := B.filter (fun x => col ∈ ((F \ M).filter (fun a => x ∈ a)).image d)
  have hBcol_le : Bcol.card ≤ Fcol.card := by
    have hex : ∀ x ∈ Bcol, ∃ a ∈ Fcol, x ∈ a := by
      intro x hx
      obtain ⟨hxB, hcol⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, haR, hda⟩ := Finset.mem_image.mp hcol
      obtain ⟨haFM, hxa⟩ := Finset.mem_filter.mp haR
      have haF := (Finset.mem_sdiff.mp haFM).1
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haF, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩, hda⟩, hxa⟩
    refine Finset.card_le_card_of_injOn (fun x => if h : x ∈ Bcol then (hex x h).choose else ∅) ?_ ?_
    · intro x hx
      have hx' : x ∈ Bcol := hx
      dsimp only; rw [dif_pos hx']; exact (hex x hx').choose_spec.1
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ Bcol := hx₁
      have hx₂' : x₂ ∈ Bcol := hx₂
      dsimp only at heq; rw [dif_pos hx₁', dif_pos hx₂'] at heq
      set a := (hex x₁ hx₁').choose
      have haF := (Finset.mem_filter.mp (Finset.mem_filter.mp (hex x₁ hx₁').choose_spec.1).1).1
      have hx₁a := (hex x₁ hx₁').choose_spec.2
      have hx₂a : x₂ ∈ a := heq ▸ (hex x₂ hx₂').choose_spec.2
      exact Finset.card_le_one.mp (LU_inter_B_le_one hB hlin haF) _
        (Finset.mem_inter.mpr ⟨hx₁a, (Finset.mem_filter.mp hx₁').1⟩) _
        (Finset.mem_inter.mpr ⟨hx₂a, (Finset.mem_filter.mp hx₂').1⟩)
  change Bcol.card ≤ U1.card / 2
  omega

/-- Sequential Hall coloring of the columns `ys : List (Fin n)` of `G = crossG L B`.
The tail of `ys` is colored first, and the head is colored last! -/
private theorem seq_hall_color {n : ℕ} (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (M : Finset (Finset (Fin n)))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B, ∀ c ∈ LU_of L B, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (ys : List (Fin n)) (hnd : ys.Nodup) (hysU : ∀ y ∈ ys, y ∈ U_of B)
    (hstep : ∀ y rest, (y :: rest) <:+ ys →
      2 * rest.length + (U_of B \ D0_of (LU_of L B) B).card / 2 + 2 ≤
        (n - 1) - ((LU_of L B \ M).filter (fun a => y ∈ a)).card) :
    let F := LU_of L B
    let G := crossG L B
    let Gpre := G.filter (fun e => e.2 ∈ ys)
    let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
    ∃ c : Fin n × Fin n → Fin (n - 1),
      (∀ e ∈ Gpre, c e ∉ (R e.1).image d ∪ (R e.2).image d) ∧
      (∀ e ∈ Gpre, ∀ f ∈ Gpre, e ≠ f → adjacent e f → c e ≠ c f) := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  set G := crossG L B with hG_def
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
  let K := (U \ D0_of F B).card / 2
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hT_le : ∀ y ∈ U, (T_of F y).card ≤ U.card - 1 := fun y hy => deg_LU_u_le hlin hcov hy
  have hR_le_T : ∀ v, (R v).card ≤ (T_of F v).card := fun v =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  induction ys with
  | nil =>
    exact ⟨fun _ => z0, by simp, by simp⟩
  | cons y rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hy_not_r : y ∉ rest := (List.nodup_cons.mp hnd).1
    have hrestU : ∀ w ∈ rest, w ∈ U := fun w hw => hysU w (List.mem_cons_of_mem y hw)
    have hstep_r : ∀ y' r', (y' :: r') <:+ rest →
        2 * r'.length + K + 2 ≤ (n - 1) - (R y').card := fun y' r' hsuf =>
      hstep y' r' (hsuf.trans (List.suffix_cons y rest))
    obtain ⟨c_r, hc_r_list, hc_r_prop⟩ := ih hnd_r hrestU hstep_r
    -- Color column y via Hall!
    let G_r := G.filter (fun e => e.2 ∈ rest)
    let X_y := B.filter (fun x => (x, y) ∈ G)
    let P_y : Finset (Fin (n - 1)) := Finset.univ \ (R y).image d
    let prev_x (x : Fin n) : Finset (Fin (n - 1)) :=
      (G_r.filter (fun e => e.1 = x)).image c_r
    let N (x : Fin n) : Finset (Fin (n - 1)) := P_y \ ((R x).image d ∪ prev_x x)
    have hP_card : (n - 1) - (R y).card ≤ P_y.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R y).image d))
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hi : ((R y).image d).card ≤ (R y).card := Finset.card_image_le
      change P_y.card + ((R y).image d).card = n - 1 at h
      omega
    have hP_ge_X : X_y.card ≤ P_y.card := by
      have hX_le_B : X_y.card ≤ B.card := Finset.card_filter_le _ _
      have hyU : y ∈ U := hysU y List.mem_cons_self
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨y, hyU⟩
      have hRy : (R y).card ≤ U.card - 1 := (hR_le_T y).trans (hT_le y hyU)
      omega
    have hprev_le : ∀ x, (prev_x x).card ≤ rest.length := by
      intro x
      have hsub : (G_r.filter (fun e => e.1 = x)).image Prod.snd ⊆ rest.toFinset := by
        intro w hw
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hinj : Set.InjOn Prod.snd ((G_r.filter (fun e => e.1 = x)) : Set (Fin n × Fin n)) := by
        intro e₁ h₁ e₂ h₂ heq
        exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      calc (prev_x x).card ≤ (G_r.filter (fun e => e.1 = x)).card := Finset.card_image_le
        _ = ((G_r.filter (fun e => e.1 = x)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ rest.toFinset.card := Finset.card_le_card hsub
        _ ≤ rest.length := List.toFinset_card_le rest
    have hN_ge : ∀ x ∈ X_y, P_y.card - (2 + rest.length) ≤ (N x).card := by
      intro x hx
      have hxB := (Finset.mem_filter.mp hx).1
      have hs := Finset.card_sdiff_add_card_eq_card (s := P_y) (t := (R x).image d ∪ prev_x x ∩ P_y)
      have h1 : P_y.card ≤ (N x).card + ((R x).image d ∪ prev_x x).card := by
        have hsub : P_y ⊆ N x ∪ ((R x).image d ∪ prev_x x) := fun c hc => by
          by_cases h : c ∈ (R x).image d ∪ prev_x x
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ((R x).image d ∪ prev_x x).card ≤ (R x).card + (prev_x x).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl)
      have hRx : (R x).card ≤ 2 := (hR_le_T x).trans (hdb x hxB)
      have hp := hprev_le x
      omega
    -- For every col ∈ P_y, at most K + rest.length vertices x ∈ X_y forbid col!
    have hforbid_le : ∀ col ∈ P_y, (X_y.filter (fun x => col ∉ N x)).card ≤ K + rest.length := by
      intro col hcolP
      have hsub : X_y.filter (fun x => col ∉ N x) ⊆
          B.filter (fun x => col ∈ (R x).image d) ∪
          (G_r.filter (fun e => c_r e = col)).image Prod.fst := by
        intro x hx
        obtain ⟨hxX, hnotN⟩ := Finset.mem_filter.mp hx
        have hmem : col ∈ (R x).image d ∪ prev_x x := by
          by_contra hn; exact hnotN (Finset.mem_sdiff.mpr ⟨hcolP, hn⟩)
        rcases Finset.mem_union.mp hmem with hR | hp
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxX).1, hR⟩)
        · obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hp
          obtain ⟨heGr, hex⟩ := Finset.mem_filter.mp he
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heGr, hce⟩, hex⟩)
      have h1 : (B.filter (fun x => col ∈ (R x).image d)).card ≤ K := Bcov_card_le hB hlin d hd col
      have h2 : ((G_r.filter (fun e => c_r e = col)).image Prod.fst).card ≤ rest.length := by
        have hinj : Set.InjOn Prod.snd ((G_r.filter (fun e => c_r e = col)) : Set (Fin n × Fin n)) := by
          intro e₁ h₁ e₂ h₂ heq
          by_contra hne
          exact hc_r_prop e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne (Or.inr heq)
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        have hsub2 : (G_r.filter (fun e => c_r e = col)).image Prod.snd ⊆ rest.toFinset := by
          intro w hw; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        calc ((G_r.filter (fun e => c_r e = col)).image Prod.fst).card
            ≤ (G_r.filter (fun e => c_r e = col)).card := Finset.card_image_le
          _ = ((G_r.filter (fun e => c_r e = col)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ rest.toFinset.card := Finset.card_le_card hsub2
          _ ≤ rest.length := List.toFinset_card_le rest
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
    have hstep_head : 2 * rest.length + K + 2 ≤ (n - 1) - (R y).card := hstep y rest (List.suffix_refl _)
    have hhall : ∀ S ⊆ X_y, S.card ≤ (S.biUnion N).card := by
      intro S hS
      by_cases hS0 : S.card = 0
      · omega
      · by_cases hsmall : S.card ≤ P_y.card - (2 + rest.length)
        · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
          have hsub : N x ⊆ S.biUnion N := Finset.subset_biUnion_of_mem N hxS
          exact (hsmall.trans (hN_ge x (hS hxS))).trans (Finset.card_le_card hsub)
        · have hallP : P_y ⊆ S.biUnion N := by
            intro col hcolP
            by_contra hnot
            have hsubF : S ⊆ X_y.filter (fun x => col ∉ N x) := fun x hxS =>
              Finset.mem_filter.mpr ⟨hS hxS, fun h => hnot (Finset.mem_biUnion.mpr ⟨x, hxS, h⟩)⟩
            have hc := (Finset.card_le_card hsubF).trans (hforbid_le col hcolP)
            omega
          exact ((Finset.card_le_card hS).trans hP_ge_X).trans (Finset.card_le_card hallP)
    obtain ⟨f, hf_in, hf_inj⟩ := hall_inj X_y N hhall
    let c (e : Fin n × Fin n) : Fin (n - 1) :=
      if h : e.2 = y ∧ e.1 ∈ X_y then f ⟨e.1, h.2⟩ else c_r e
    refine ⟨c, ?_, ?_⟩
    · intro e he
      obtain ⟨heG, hey_in⟩ := Finset.mem_filter.mp he
      rcases List.mem_cons.mp hey_in with hey | herest
      · have hxX : e.1 ∈ X_y := Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1, hey ▸ heG⟩
        dsimp only [c]; rw [dif_pos ⟨hey, hxX⟩]
        have hfmem := hf_in ⟨e.1, hxX⟩
        obtain ⟨hfP, hfnot⟩ := Finset.mem_sdiff.mp hfmem
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hfnot (Finset.mem_union_left _ h1)
        · exact (Finset.mem_sdiff.mp hfP).2 (hey ▸ h2)
      · have hne : e.2 ≠ y := fun h => hy_not_r (h ▸ herest)
        dsimp only [c]; rw [dif_neg (fun h => hne h.1)]
        exact hc_r_list e (Finset.mem_filter.mpr ⟨heG, herest⟩)
    · intro e₁ he₁ e₂ he₂ hne hadj
      obtain ⟨he₁G, he₁in⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂G, he₂in⟩ := Finset.mem_filter.mp he₂
      rcases List.mem_cons.mp he₁in with h1y | h1r <;> rcases List.mem_cons.mp he₂in with h2y | h2r
      · have hx₁ : e₁.1 ∈ X_y := Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he₁G).1).1, h1y ▸ he₁G⟩
        have hx₂ : e₂.1 ∈ X_y := Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he₂G).1).1, h2y ▸ he₂G⟩
        dsimp only [c]; rw [dif_pos ⟨h1y, hx₁⟩, dif_pos ⟨h2y, hx₂⟩]
        intro hcol
        have hxeq : e₁.1 = e₂.1 := congrArg Subtype.val (hf_inj hcol)
        exact hne (Prod.ext hxeq (h1y.trans h2y.symm))
      · have hx₁ : e₁.1 ∈ X_y := Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he₁G).1).1, h1y ▸ he₁G⟩
        have h2ne : e₂.2 ≠ y := fun h => hy_not_r (h ▸ h2r)
        dsimp only [c]; rw [dif_pos ⟨h1y, hx₁⟩, dif_neg (fun h => h2ne h.1)]
        have hxeq : e₁.1 = e₂.1 := hadj.resolve_right (fun h => h2ne (h.symm.trans h1y))
        intro hcol
        have hfnot := (Finset.mem_sdiff.mp (hf_in ⟨e₁.1, hx₁⟩)).2
        exact hfnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₂G, h2r⟩, hxeq.symm⟩, hcol.symm⟩))
      · have hx₂ : e₂.1 ∈ X_y := Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he₂G).1).1, h2y ▸ he₂G⟩
        have h1ne : e₁.2 ≠ y := fun h => hy_not_r (h ▸ h1r)
        dsimp only [c]; rw [dif_neg (fun h => h1ne h.1), dif_pos ⟨h2y, hx₂⟩]
        have hxeq : e₁.1 = e₂.1 := hadj.resolve_right (fun h => h1ne (h.trans h2y))
        intro hcol
        have hfnot := (Finset.mem_sdiff.mp (hf_in ⟨e₂.1, hx₂⟩)).2
        exact hfnot (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₁G, h1r⟩, hxeq⟩, hcol⟩))
      · have h1ne : e₁.2 ≠ y := fun h => hy_not_r (h ▸ h1r)
        have h2ne : e₂.2 ≠ y := fun h => hy_not_r (h ▸ h2r)
        dsimp only [c]; rw [dif_neg (fun h => h1ne h.1), dif_neg (fun h => h2ne h.1)]
        exact hc_r_prop e₁ (Finset.mem_filter.mpr ⟨he₁G, h1r⟩) e₂ (Finset.mem_filter.mpr ⟨he₂G, h2r⟩) hne hadj

/-- Every `x ∈ B` satisfies `deg_{G'}(x) + 2 * |T(x)| ≤ |U \ D₀|` in the residual grid
`G' = G.filter (·.2 ∈ U \ Y_pre)` whenever `D₀ ⊆ Y_pre`. -/
private lemma row_G'_le_sub_two_mul_T {n : ℕ} {L : Finset (Finset (Fin n))} {B Y_pre : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hD0sub : D0_of (LU_of L B) B ⊆ Y_pre)
    {x : Fin n} (hxB : x ∈ B) :
    (row ((crossG L B).filter (fun e => e.2 ∈ U_of B \ Y_pre)) x).card +
      2 * (T_of (LU_of L B) x).card ≤ (U_of B \ D0_of (LU_of L B) B).card := by
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  let G' := G.filter (fun e => e.2 ∈ U \ Y_pre)
  have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
  have hrc : (row G x).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card :=
    row_crossG_card hB hlin hcov hxB
  have h2T : 2 * (T_of F x).card ≤ (T_of F x).sum (fun a => (a ∩ U).card) := by
    calc 2 * (T_of F x).card = (T_of F x).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hpart := Finset.card_filter_add_card_filter_not (s := U) (fun y => (x, y) ∈ G)
  have hrow_eq : (row G x).card = (U.filter (fun y => (x, y) ∈ G)).card := by
    refine Finset.card_bij (fun e _ => e.2)
      (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hGsub (Finset.mem_filter.mp he).1)).2,
        (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp he).1⟩)
      (fun e₁ h₁ e₂ h₂ heq => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
      (fun y hy => ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩, rfl⟩)
  have hmiss_eq : U.filter (fun y => (x, y) ∉ G) = (U \ D0_of F B).filter (fun y => (x, y) ∉ G) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨hyU, hnG⟩ => ⟨⟨hyU, fun hyD => hnG (D0_complete_crossG hB hsize hlin hcov hyD hxB)⟩, hnG⟩,
      fun ⟨⟨hyU, _⟩, hnG⟩ => ⟨hyU, hnG⟩⟩
  rw [hmiss_eq] at hpart
  have hrow'_sub : (row G' x).image Prod.snd ⊆ (U \ D0_of F B).filter (fun y => (x, y) ∈ G) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨heG', hex⟩ := Finset.mem_filter.mp he
    obtain ⟨heG, heUrem⟩ := Finset.mem_filter.mp heG'
    obtain ⟨hyU, hyY⟩ := Finset.mem_sdiff.mp heUrem
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, fun hyD => hyY (hD0sub hyD)⟩, hex ▸ heG⟩
  have hinj : Set.InjOn Prod.snd ((row G' x) : Set (Fin n × Fin n)) := fun e₁ h₁ e₂ h₂ heq =>
    Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
  have hpart1 := Finset.card_filter_add_card_filter_not (s := U \ D0_of F B) (fun y => (x, y) ∈ G)
  have hrc' : (row G' x).card ≤ ((U \ D0_of F B).filter (fun y => (x, y) ∈ G)).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hrow'_sub
  change (row G' x).card + 2 * (T_of F x).card ≤ (U \ D0_of F B).card
  omega

set_option maxHeartbeats 1200000 in
/-- **Theorem 4 (Master Sequential-Hall + Residual Grid Closure)**:
Given `Y_pre ⊆ U` (`D₀ ⊆ Y_pre`, `r = |Y_pre| ≥ 1`, `4 ≤ b - r`, `|B₀| + |B₁| < |D₀|`, `|D₀| ≤ b - r`),
such that `∀ y ∈ U \ Y_pre, r + 1 ≤ hitB y`, Hall holds on `Y_pre`, `M ⊆ H₂` covers `Z₁` (and `y_head` if `b < 2*r + K`),
and either Mode 1 or Mode 2 holds, with `r - |D₀| ≤ b - u + 2`, then `L` is `n`-colorable! -/
private theorem close_by_Ypre {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (hB01_lt : (B0_of (LU_of L B) B).card + (B1_of (LU_of L B) B).card < (D0_of (LU_of L B) B).card)
    (Y_pre : Finset (Fin n)) (hYsub : Y_pre ⊆ U_of B) (hD0sub : D0_of (LU_of L B) B ⊆ Y_pre)
    (hr_pos : 1 ≤ Y_pre.card) (hd'_ge4 : 4 ≤ B.card - Y_pre.card)
    (hB0_le_rem : (B0_of (LU_of L B) B).card ≤ (U_of B \ Y_pre).card)
    (hD0_le_d' : (D0_of (LU_of L B) B).card ≤ B.card - Y_pre.card)
    (hrem_hit : ∀ y ∈ U_of B \ Y_pre, Y_pre.card + 1 ≤ hitB_of (LU_of L B) B y)
    (hs_bound : Y_pre.card - (D0_of (LU_of L B) B).card ≤ B.card - (U_of B).card + 2)
    (hhall : Y_pre.card = 1 ∨ 2 * Y_pre.card + (U_of B \ D0_of (LU_of L B) B).card / 2 ≤ B.card + 1)
    (M : Finset (Finset (Fin n))) (hMH : M ⊆ H2_of L B)
    (hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hMcov_Z1 : ∀ y ∈ U_of B \ Y_pre, hitB_of (LU_of L B) B y = Y_pre.card + 1 →
      (T_of (LU_of L B) y).card = (U_of B).card - 1 → y ∈ Vcov M)
    (hMcov_head : (2 ≤ Y_pre.card ∧ B.card < 2 * Y_pre.card + (U_of B \ D0_of (LU_of L B) B).card / 2) →
      ∃ y ∈ Y_pre, (T_of (LU_of L B) y).card ≤ (U_of B).card - 2 ∨ y ∈ Vcov M)
    (hmode : ((U_of B).card + 2 ≤ B.card ∨ (B0_of (LU_of L B) B = ∅ ∧
        (B1_of (LU_of L B) B = ∅ ∨ Y_pre.card - (D0_of (LU_of L B) B).card ≤ B.card - (U_of B).card + 1))) ∨
      (B1_of (LU_of L B) B = ∅ ∨ Y_pre = D0_of (LU_of L B) B)) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  set r := Y_pre.card
  set d' := B.card - r
  set U_rem := U \ Y_pre
  let K := (U \ D0_of F B).card / 2
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hT_le : ∀ y ∈ U, (T_of F y).card ≤ U.card - 1 := fun y hy => deg_LU_u_le hlin hcov hy
  have hcolG : ∀ y ∈ U, (col G y).card + hitB_of F B y = B.card := fun y hy => col_crossG_card hB hsize hlin hcov hy
  have hMF : M ⊆ F := hMH.trans (Finset.filter_subset _ _)
  have hMd : ∀ a ∈ M, Disjoint a B := fun a ha => pair_mem_H2_disjoint (hMH ha)
  have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
  have hUrem_card : U_rem.card = U.card - r := by
    have h := Finset.card_sdiff_add_card_eq_card hYsub
    change U_rem.card + r = U.card at h; omega
  obtain ⟨d, hd⟩ := exists_d_chang_lawler L B hB hlin hdb hu7 hub
  let R (v : Fin n) := (F \ M).filter (fun a => v ∈ a)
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
  -- Order Y_pre as a nodup list `ys` with `y_head` at the head if needed!
  have hys_ex : ∃ ys : List (Fin n), ys.Nodup ∧ (∀ y, y ∈ ys ↔ y ∈ Y_pre) ∧
      ∀ y rest, (y :: rest) <:+ ys → 2 * rest.length + K + 2 ≤ (n - 1) - (R y).card := by
    by_cases hneed : 2 ≤ r ∧ B.card < 2 * r + K
    · obtain ⟨yh, hyhY, hyh_ok⟩ := hMcov_head hneed
      let ys := yh :: (Y_pre.erase yh).toList
      have hnd : ys.Nodup := List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
      have hmem : ∀ y, y ∈ ys ↔ y ∈ Y_pre := fun y => by
        simp only [ys, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun he => he ▸ hyhY) And.right,
          fun hy => by by_cases h : y = yh; exact Or.inl h; exact Or.inr ⟨h, hy⟩⟩
      have hlen : ys.length = r := by
        dsimp only [ys]; rw [List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hyhY]; omega
      refine ⟨ys, hnd, hmem, fun y rest hsuf => ?_⟩
      have hyU : y ∈ U := hYsub ((hmem y).mp (hsuf.subset List.mem_cons_self))
      have hTle : (T_of F y).card ≤ U.card - 1 := hT_le y hyU
      have hlen_le : rest.length + 1 ≤ r := by
        have := hsuf.length_le; rw [List.length_cons] at this; omega
      by_cases htop : rest.length + 1 = r
      · -- (y :: rest) = ys, so y = yh!
        have heq_l : y :: rest = ys := List.IsSuffix.eq_of_length hsuf (by rw [List.length_cons, hlen, htop])
        have hy_eq : y = yh := (List.cons.inj heq_l).1
        have hRy : (R y).card ≤ U.card - 2 := by
          rw [hy_eq]
          rcases hyh_ok with h1 | h2
          · exact (hR_le_T yh).trans h1
          · have := hR_dec yh (hYsub hyhY) h2; have := hT_le yh (hYsub hyhY); omega
        have h2r : 2 * r + K ≤ B.card + 1 := by rcases hhall with h1 | h2; omega; exact h2
        omega
      · have hRy : (R y).card ≤ U.card - 1 := (hR_le_T y).trans hTle
        have h2r : 2 * r + K ≤ B.card + 1 := by rcases hhall with h1 | h2; omega; exact h2
        omega
    · let ys := Y_pre.toList
      have hnd : ys.Nodup := Finset.nodup_toList _
      have hmem : ∀ y, y ∈ ys ↔ y ∈ Y_pre := fun y => Finset.mem_toList
      have hlen : ys.length = r := Finset.length_toList _
      refine ⟨ys, hnd, hmem, fun y rest hsuf => ?_⟩
      have hyU : y ∈ U := hYsub ((hmem y).mp (hsuf.subset List.mem_cons_self))
      have hRy : (R y).card ≤ U.card - 1 := (hR_le_T y).trans (hT_le y hyU)
      have hlen_le : rest.length + 1 ≤ r := by
        have := hsuf.length_le; rw [List.length_cons] at this; omega
      have hK_le : K ≤ U.card / 2 := Nat.div_le_div_right (Finset.card_le_card Finset.sdiff_subset)
      omega
  obtain ⟨ys, hys_nd, hys_mem, hys_step⟩ := hys_ex
  obtain ⟨c_pre, hc_pre_list, hc_pre_prop⟩ := seq_hall_color (by omega) L B M hB hlin hcov hdb d hd ys hys_nd
    (fun y hy => hYsub ((hys_mem y).mp hy)) hys_step
  -- Residual grid G' = G.filter (·.2 ∈ U_rem)!
  let G_pre := G.filter (fun e => e.2 ∈ ys)
  let G' := G.filter (fun e => e.2 ∈ U_rem)
  have hG'_sub : G' ⊆ B ×ˢ U_rem := fun e he => by
    obtain ⟨heG, heU⟩ := Finset.mem_filter.mp he
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hGsub heG)).1, heU⟩
  let lists' (e : Fin n × Fin n) : Finset (Fin (n - 1)) :=
    Finset.univ \ (((R e.1).image d ∪ (R e.2).image d) ∪ (G_pre.filter (fun f => f.1 = e.1)).image c_pre)
  have hlists'_ge : ∀ e ∈ G', n - 1 ≤ (lists' e).card + (R e.1).card + (R e.2).card + r := by
    intro e _
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (((R e.1).image d ∪ (R e.2).image d) ∪
      (G_pre.filter (fun f => f.1 = e.1)).image c_pre))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (((R e.1).image d ∪ (R e.2).image d) ∪ (G_pre.filter (fun f => f.1 = e.1)).image c_pre).card ≤
        (R e.1).card + (R e.2).card + ((G_pre.filter (fun f => f.1 = e.1)).image c_pre).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) le_rfl)
    have h3 : ((G_pre.filter (fun f => f.1 = e.1)).image c_pre).card ≤ r := by
      have hinj : Set.InjOn Prod.snd ((G_pre.filter (fun f => f.1 = e.1)) : Set (Fin n × Fin n)) := fun f₁ h₁ f₂ h₂ heq =>
        Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      have hsub : (G_pre.filter (fun f => f.1 = e.1)).image Prod.snd ⊆ Y_pre := fun w hw => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
        exact (hys_mem _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      calc ((G_pre.filter (fun f => f.1 = e.1)).image c_pre).card
          ≤ (G_pre.filter (fun f => f.1 = e.1)).card := Finset.card_image_le
        _ = ((G_pre.filter (fun f => f.1 = e.1)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ r := Finset.card_le_card hsub
    change (lists' e).card + _ = n - 1 at h1
    omega
  -- Column degrees in G': EVERY y ∈ U_rem has col G' y ≤ d' - 1!
  have hcol'_eq : ∀ y ∈ U_rem, (col G' y).card = (col G y).card := fun y hy => by
    congr 1; ext e; simp only [col, G', Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.symm ▸ hy⟩, h2⟩⟩
  have hdegR' : ∀ y, (col G' y).card ≤ d' - 1 := by
    intro y
    by_cases hy : y ∈ U_rem
    · rw [hcol'_eq y hy]
      have hc := hcolG y (Finset.mem_sdiff.mp hy).1
      have hh := hrem_hit y hy; omega
    · have h0 : col G' y = ∅ := Finset.filter_eq_empty_iff.mpr fun e he hey => hy (hey ▸ (Finset.mem_filter.mp he).2)
      rw [h0, Finset.card_empty]; omega
  -- Row degree bound from row_G'_le_sub_two_mul_T!
  have hU1_card : (U \ D0_of F B).card + (D0_of F B).card = U.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hD0_le_r : (D0_of F B).card ≤ r := Finset.card_le_card hD0sub
  have hrow'_B2 : ∀ x ∈ B2_of F B, (row G' x).card ≤ d' - 2 := by
    intro x hx2
    obtain ⟨hxB, hxT2⟩ := Finset.mem_filter.mp hx2
    have h1 : (row G' x).card + 2 * (T_of F x).card ≤ (U \ D0_of F B).card :=
      row_G'_le_sub_two_mul_T hB hsize hlin hcov hD0sub hxB
    clear hMcov_head
    omega
  -- U_good in U_rem: vertices with |R y| ≤ U.card - 2 (covers all col G' y = d' - 1)!
  let U_good := U_rem.filter (fun y => (R y).card ≤ U.card - 2)
  have hD1'_sub : ∀ y ∈ U_rem, (col G' y).card = d' - 1 → y ∈ U_good := by
    intro y hy hcol
    rw [hcol'_eq y hy] at hcol
    have hyU := (Finset.mem_sdiff.mp hy).1
    have hc := hcolG y hyU
    have hhit : hitB_of F B y = r + 1 := by omega
    have hTle : (T_of F y).card ≤ U.card - 1 := hT_le y hyU
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    by_cases hT1 : (T_of F y).card = U.card - 1
    · have := hR_dec y hyU (hMcov_Z1 y hy hhit hT1); omega
    · have := hR_le_T y; omega
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  -- Color G' using Mode 1 (`color_grid_deg_d_sub_1`) or Mode 2 (`color_grid_tierB` / `color_grid_two_bot`)!
  have hcG'_ex : ∃ c' : Fin n × Fin n → Fin (n - 1), (∀ e ∈ G', c' e ∈ lists' e) ∧
      ∀ e ∈ G', ∀ f ∈ G', e ≠ f → adjacent e f → c' e ≠ c' f := by
    rcases hmode with hmode1 | hmode2
    · -- Mode 1: U.card + 2 ≤ B.card ∨ B0 = ∅! Max degree on BOTH sides is ≤ d' - 1!
      let B1_arg := if U.card + 2 ≤ B.card then (∅ : Finset (Fin n)) else B1_of F B
      refine color_grid_deg_d_sub_1 G' d' hd'_ge4
        (fun x => by
          have h1 := (row_bound hG'_sub x).1
          by_cases hgap : U.card + 2 ≤ B.card
          · omega
          · obtain ⟨hB0_eq, hB1_ok⟩ := hmode1.resolve_left hgap
            by_cases hxB : x ∈ B
            · have hpos : 1 ≤ (T_of F x).card := by
                by_contra hlt; have h0 : x ∈ B0_of F B := Finset.mem_filter.mpr ⟨hxB, by omega⟩
                rw [hB0_eq] at h0; exact Finset.notMem_empty x h0
              by_cases hx1 : (T_of F x).card = 1
              · rcases hB1_ok with hB1_eq | hs1
                · have h1 : x ∈ B1_of F B := Finset.mem_filter.mpr ⟨hxB, hx1⟩
                  rw [hB1_eq] at h1; exact (Finset.notMem_empty x h1).elim
                · have h1 : (row G' x).card + 2 * (T_of F x).card ≤ (U \ D0_of F B).card :=
                    row_G'_le_sub_two_mul_T hB hsize hlin hcov hD0sub hxB
                  omega
              · have hx2 : x ∈ B2_of F B := Finset.mem_filter.mpr ⟨hxB, by have := hdb x hxB; omega⟩
                have := hrow'_B2 x hx2; omega
            · have h0 : row G' x = ∅ := Finset.filter_eq_empty_iff.mpr fun e he hex =>
                hxB (hex ▸ (Finset.mem_product.mp (hG'_sub he)).1)
              rw [h0, Finset.card_empty]; omega)
        hdegR' B1_arg U_good
        (fun x hxd => by
          dsimp only [B1_arg]; split_ifs with hgap
          · have := (row_bound hG'_sub x).1; omega
          · have hxB : x ∈ B := by
              obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row G' x).card by omega)
              exact (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.mem_filter.mp he).1)).1
            have hB0_eq : B0_of F B = ∅ := (hmode1.resolve_left hgap).1
            have hpos : 1 ≤ (T_of F x).card := by
              by_contra hlt; have h0 : x ∈ B0_of F B := Finset.mem_filter.mpr ⟨hxB, by omega⟩
              rw [hB0_eq] at h0; exact Finset.notMem_empty x h0
            by_contra hn1
            have hx2 : x ∈ B2_of F B := Finset.mem_filter.mpr ⟨hxB, by
              have := hdb x hxB; have : (T_of F x).card ≠ 1 := fun h => hn1 (Finset.mem_filter.mpr ⟨hxB, h⟩); omega⟩
            have := hrow'_B2 x hx2; omega)
        (fun y hyd => by
          have hyU : y ∈ U_rem := by
            obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col G' y).card by omega)
            exact (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.mem_filter.mp he).1)).2
          exact hD1'_sub y hyU hyd)
        z0 lists'
        (fun e he hxB1 hyUg => by
          have hl := hlists'_ge e he
          have hRx : (R e.1).card ≤ 1 := by
            dsimp only [B1_arg] at hxB1; split_ifs at hxB1
            · exact (Finset.notMem_empty _ hxB1).elim
            · have := hR_le_T e.1; have := (Finset.mem_filter.mp hxB1).2; omega
          have hRy := (Finset.mem_filter.mp hyUg).2
          omega)
        (fun e he hxB1 => by
          have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
          have hl := hlists'_ge e he
          have hRx : (R e.1).card ≤ 1 := by
            dsimp only [B1_arg] at hxB1; split_ifs at hxB1
            · exact (Finset.notMem_empty _ hxB1).elim
            · have := hR_le_T e.1; have := (Finset.mem_filter.mp hxB1).2; omega
          have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
          omega)
        (fun e he hyUg => by
          have hxB := (Finset.mem_product.mp (hG'_sub he)).1
          have hl := hlists'_ge e he
          have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
          have hRy := (Finset.mem_filter.mp hyUg).2
          omega)
        (fun e he => by
          have hxB := (Finset.mem_product.mp (hG'_sub he)).1
          have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
          have hl := hlists'_ge e he
          have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
          have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
          omega)
    · -- Mode 2: B1 = ∅ ∨ Y_pre = D0! Every x ∈ B \ B0 has deg_{G'}(x) ≤ d' - 2!
      have hrestL' : ∀ x ∈ B \ B0_of F B, (row G' x).card ≤ d' - 2 := by
        intro x hx
        obtain ⟨hxB, hx0⟩ := Finset.mem_sdiff.mp hx
        have hpos : 1 ≤ (T_of F x).card := by by_contra hlt; exact hx0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
        by_cases hx2 : (T_of F x).card = 2
        · exact hrow'_B2 x (Finset.mem_filter.mpr ⟨hxB, hx2⟩)
        · have hx1 : (T_of F x).card = 1 := by have := hdb x hxB; omega
          rcases hmode2 with hB1_0 | hYD0
          · have hin : x ∈ B1_of F B := Finset.mem_filter.mpr ⟨hxB, hx1⟩
            rw [hB1_0] at hin; exact (Finset.notMem_empty x hin).elim
          · -- Y_pre = D0: row_G'_le_sub_two_mul_T gives deg_{G'}(x) + 2 ≤ U.card - |D0| = U.card - r ≤ d'!
            have h1 : (row G' x).card + 2 * (T_of F x).card ≤ (U \ D0_of F B).card :=
              row_G'_le_sub_two_mul_T hB hsize hlin hcov hD0sub hxB
            have hr_eq : r = (D0_of F B).card := by dsimp only [r]; rw [hYD0]
            omega
      have hD0'_empty : U_rem.filter (fun y => (col G' y).card = d') = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun y _ h => by have := hdegR' y; omega
      have hB0_lt_d' : (B0_of F B).card + 1 ≤ d' := by omega
      by_cases hUg2 : (∃ y ∈ U_rem, d' - 1 ≤ (col G' y).card) → 2 ≤ U_good.card
      · refine color_grid_tierB B U_rem G' d' hd'_ge4 hG'_sub (by omega)
          (B0_of F B) (B0_of F B) (Finset.Subset.refl _) (Finset.filter_subset _ _) hB0_lt_d' hB0_le_rem
          (fun x hx y hy => Finset.mem_filter.mpr ⟨B0_complete_crossG hB hlin hcov hx (Finset.mem_sdiff.mp hy).1, hy⟩)
          hrestL' (fun y => by have := hdegR' y; omega)
          (by rw [hD0'_empty, Finset.card_empty]; omega)
          (fun y hy hcol => by have := hdegR' y; omega)
          U_good (Finset.filter_subset _ _)
          (fun y hy hcol => hD1'_sub y hy (by have := hdegR' y; omega))
          hUg2 z0 lists'
          (fun e he hx0 => by
            have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
            have hl := hlists'_ge e he
            have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp hx0).2; omega
            have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
            omega)
          (fun e he hx0 _ => by
            have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
            have hl := hlists'_ge e he
            have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp hx0).2; omega
            have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
            omega)
          (fun e he hx0 => by
            have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
            have hl := hlists'_ge e he
            have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp hx0).2; omega
            have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
            omega)
          (fun e he hyUg => by
            have hxB := (Finset.mem_product.mp (hG'_sub he)).1
            have hl := hlists'_ge e he
            have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
            have hRy := (Finset.mem_filter.mp hyUg).2
            omega)
          (fun e he => by
            have hxB := (Finset.mem_product.mp (hG'_sub he)).1
            have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
            have hl := hlists'_ge e he
            have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
            have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
            omega)
      · -- U_good = {y₀} has size 1!
        push Not at hUg2
        obtain ⟨⟨y₀, hy₀Urem, hy₀deg⟩, hUg_lt2⟩ := hUg2
        have hy₀Ug : y₀ ∈ U_good := hD1'_sub y₀ hy₀Urem (by have := hdegR' y₀; omega)
        have hUg_eq : U_good = {y₀} := by
          have h1 : U_good.card = 1 := by have := Finset.card_pos.mpr ⟨y₀, hy₀Ug⟩; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
          have : y₀ = w := Finset.mem_singleton.mp (hw ▸ hy₀Ug)
          rw [hw, this]
        by_cases hB0_empty : B0_of F B = ∅
        · -- B0 = ∅ ⇒ EVERY x ∈ B has deg_{G'}(x) ≤ d' - 2, so color_grid_deg_d_sub_1 with B₁ = ∅ works directly!
          refine color_grid_deg_d_sub_1 G' d' hd'_ge4
            (fun x => by
              by_cases hxB : x ∈ B
              · have := hrestL' x (Finset.mem_sdiff.mpr ⟨hxB, by rw [hB0_empty]; simp⟩); omega
              · have h0 : row G' x = ∅ := Finset.filter_eq_empty_iff.mpr fun e he hex =>
                  hxB (hex ▸ (Finset.mem_product.mp (hG'_sub he)).1)
                rw [h0, Finset.card_empty]; omega)
            hdegR' ∅ U_good
            (fun x hxd => by
              have hxB : x ∈ B := by
                obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row G' x).card by omega)
                exact (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.mem_filter.mp he).1)).1
              have := hrestL' x (Finset.mem_sdiff.mpr ⟨hxB, by rw [hB0_empty]; simp⟩); omega)
            (fun y hyd => by
              have hyU : y ∈ U_rem := by
                obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col G' y).card by omega)
                exact (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.mem_filter.mp he).1)).2
              exact hD1'_sub y hyU hyd)
            z0 lists' (by simp) (by simp)
            (fun e he hyUg => by
              have hxB := (Finset.mem_product.mp (hG'_sub he)).1
              have hl := hlists'_ge e he
              have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
              have hRy := (Finset.mem_filter.mp hyUg).2
              omega)
            (fun e he => by
              have hxB := (Finset.mem_product.mp (hG'_sub he)).1
              have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
              have hl := hlists'_ge e he
              have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB)
              have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
              omega)
        · -- B0 ≠ ∅ and U_good = {y₀}! Match B0 into U_rem covering B0 and {y₀} as M₁, then match A₁ into U_rem as M₂, call color_grid_two_bot!
          have hB0_pos : 1 ≤ (B0_of F B).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0_empty)
          have hB0_comp' : ∀ x ∈ B0_of F B, ∀ y ∈ U_rem, (x, y) ∈ G' := fun x hx y hy =>
            Finset.mem_filter.mpr ⟨B0_complete_crossG hB hlin hcov hx (Finset.mem_sdiff.mp hy).1, hy⟩
          have hhall1 : ∀ S ⊆ ({y₀} : Finset (Fin n)), S.card ≤ (S.biUnion (fun y => (B0_of F B).filter fun x => (x, y) ∈ G')).card := by
            intro S hS
            by_cases hS0 : S.card = 0
            · omega
            · obtain ⟨y, hyS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
              have hsub : B0_of F B ⊆ S.biUnion (fun y' => (B0_of F B).filter fun x => (x, y') ∈ G') := fun x hx =>
                Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hx, hB0_comp' x hx y (Finset.mem_singleton.mp (hS hyS) ▸ hy₀Urem)⟩⟩
              have hc := Finset.card_le_card hS; rw [Finset.card_singleton] at hc
              exact (hc.trans hB0_pos).trans (Finset.card_le_card hsub)
          obtain ⟨M₁, hM₁E, hM₁m, hM₁B₀, hM₁y₀, hM₁inB₀⟩ :=
            matching_cover_AD_left G' (B0_of F B) {y₀} hhall1 (fun x hx => by
              change (B0_of F B).card ≤ (row G' x).card
              have hsub : U_rem.image (fun y => (x, y)) ⊆ row G' x := fun e he => by
                obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact Finset.mem_filter.mpr ⟨hB0_comp' x hx y hy, rfl⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hc
              omega)
          let E₁ := G' \ M₁
          have hE₁L : ∀ x, (row E₁ x).card ≤ d' - 1 := fun x =>
            row_card_sub_matching_le hM₁E x (d' - 1) (by have := (row_bound hG'_sub x).1; omega) (fun h => by
              obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row G' x).card by omega)
              have hxB : x ∈ B := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.mem_filter.mp he).1)).1
              by_cases hx0 : x ∈ B0_of F B
              · exact hM₁B₀ x hx0
              · have := hrestL' x (Finset.mem_sdiff.mpr ⟨hxB, hx0⟩); omega)
          have hE₁R : ∀ y, (col E₁ y).card ≤ d' - 2 := fun y =>
            col_card_sub_matching_le hM₁E y (d' - 2) (by have := hdegR' y; omega) (fun h => by
              have hyU : y ∈ U_rem := by
                obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col G' y).card by omega)
                exact (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.mem_filter.mp he).1)).2
              have hyUg : y ∈ U_good := hD1'_sub y hyU (by omega)
              rw [hUg_eq] at hyUg; exact hM₁y₀ y hyUg)
          let A₁ := B.filter (fun x => (row E₁ x).card = d' - 1)
          have hA₁_sub : A₁ ⊆ B0_of F B := fun x hx => by
            obtain ⟨hxB, hxd⟩ := Finset.mem_filter.mp hx
            by_contra hn
            have h1 := hrestL' x (Finset.mem_sdiff.mpr ⟨hxB, hn⟩)
            have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin n × Fin n => e.1 = x) (Finset.sdiff_subset : E₁ ⊆ G'))
            change (row E₁ x).card ≤ (row G' x).card at h2; omega
          have hM₂_ex : ∃ M₂ ⊆ E₁, isMatching M₂ ∧ (∀ x ∈ A₁, ∃ e ∈ M₂, e.1 = x) ∧ (∀ e ∈ M₂, e.1 ∈ B0_of F B) := by
            by_cases hA₁_0 : A₁ = ∅
            · exact ⟨∅, Finset.empty_subset _, by simp [isMatching], by simp [hA₁_0], by simp⟩
            · have hA₁_lt_Y : A₁.card + 1 ≤ U_rem.card := by
                obtain ⟨x, hxA₁⟩ := Finset.nonempty_iff_ne_empty.mpr hA₁_0
                have h1 := (Finset.mem_filter.mp hxA₁).2
                rw [row_sdiff_matching hM₁E x] at h1
                obtain ⟨e, heM, hex⟩ := hM₁B₀ x (hA₁_sub hxA₁)
                have hpos : 0 < (row M₁ x).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hex⟩⟩
                have hle := (row_bound hG'_sub x).1
                have hA₁_le := Finset.card_le_card hA₁_sub
                omega
              obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, _, hM₂inA⟩ :=
                extract_bot_matching_after_one B U_rem G' M₁ hG'_sub hM₁E hM₁m A₁ ∅
                  (fun x hx => hB0_comp' x (hA₁_sub hx)) (Finset.empty_subset _)
                  (by rw [Finset.card_empty]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA₁_0))
                  hA₁_lt_Y
              exact ⟨M₂, hM₂E₁, hM₂m, hM₂A, fun e he => hA₁_sub (hM₂inA e he)⟩
          obtain ⟨M₂, hM₂E₁, hM₂m, hM₂A, hM₂inB₀⟩ := hM₂_ex
          have hM₂E : M₂ ⊆ G' := hM₂E₁.trans Finset.sdiff_subset
          have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM₂E₁ h2)).2 h1
          have hsdiff_eq : G' \ (M₁ ∪ M₂) = E₁ \ M₂ := by ext e; simp only [E₁, Finset.mem_sdiff, Finset.mem_union]; tauto
          refine color_grid_two_bot G' M₁ M₂ d' (by omega) hM₁E hM₂E hM₁m hM₂m hdisj
            (fun x => by
              rw [hsdiff_eq]; refine row_card_sub_matching_le hM₂E₁ x (d' - 2) (by have := hE₁L x; omega) (fun h => by
                obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E₁ x).card by omega)
                have hxB : x ∈ B := (Finset.mem_filter.mp he).2 ▸ (Finset.mem_product.mp (hG'_sub (Finset.sdiff_subset (Finset.mem_filter.mp he).1))).1
                exact hM₂A x (Finset.mem_filter.mpr ⟨hxB, by omega⟩)))
            (fun y => by
              rw [hsdiff_eq]
              exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hE₁R y))
            z0 lists' (fun e he => ?_)
          have hxB := (Finset.mem_product.mp (hG'_sub he)).1
          have hyU := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hG'_sub he)).2).1
          have hl := hlists'_ge e he
          have hRy : (R e.2).card ≤ U.card - 1 := (hR_le_T e.2).trans (hT_le e.2 hyU)
          by_cases h1 : ∀ f ∈ M₁, f.1 ≠ e.1
          · by_cases h2 : ∀ f ∈ M₂, f.1 ≠ e.1
            · simp only [if_pos (And.intro h1 h2)]
              have hRx : (R e.1).card ≤ 2 := (hR_le_T e.1).trans (hdb e.1 hxB); omega
            · push Not at h2
              obtain ⟨f, hf, hfe⟩ := h2
              simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.2 f hf hfe), if_pos h1]
              have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp (hfe ▸ hM₂inB₀ f hf)).2; omega
              omega
          · push Not at h1
            obtain ⟨f, hf, hfe⟩ := h1
            simp only [if_neg (fun h : (∀ f ∈ M₁, f.1 ≠ e.1) ∧ (∀ f ∈ M₂, f.1 ≠ e.1) => h.1 f hf hfe),
              if_neg (fun h : ∀ f ∈ M₁, f.1 ≠ e.1 => h f hf hfe), add_zero]
            have hRx : (R e.1).card = 0 := by have := hR_le_T e.1; have := (Finset.mem_filter.mp (hfe ▸ hM₁inB₀ f hf)).2; omega
            omega
  obtain ⟨c', hc'_list, hc'_prop⟩ := hcG'_ex
  -- Combine c_pre (on G_pre) and c' (on G') into a proper coloring of G!
  let cG (e : Fin n × Fin n) : Fin (n - 1) := if e.2 ∈ Y_pre then c_pre e else c' e
  refine extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d
    (fun a ha c hc hne hmeet => hd a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
    cG ?_ ?_
  · intro e he
    by_cases hy : e.2 ∈ Y_pre
    · dsimp only [cG]; rw [if_pos hy]
      exact hc_pre_list e (Finset.mem_filter.mpr ⟨he, (hys_mem _).mpr hy⟩)
    · dsimp only [cG]; rw [if_neg hy]
      have he' : e ∈ G' := Finset.mem_filter.mpr ⟨he, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hGsub he)).2, hy⟩⟩
      intro hmem
      exact (Finset.mem_sdiff.mp (hc'_list e he')).2 (Finset.mem_union_left _ hmem)
  · intro e₁ he₁ e₂ he₂ hne hadj
    by_cases h1 : e₁.2 ∈ Y_pre <;> by_cases h2 : e₂.2 ∈ Y_pre
    · dsimp only [cG]; rw [if_pos h1, if_pos h2]
      exact hc_pre_prop e₁ (Finset.mem_filter.mpr ⟨he₁, (hys_mem _).mpr h1⟩)
        e₂ (Finset.mem_filter.mpr ⟨he₂, (hys_mem _).mpr h2⟩) hne hadj
    · dsimp only [cG]; rw [if_pos h1, if_neg h2]
      have hxeq : e₁.1 = e₂.1 := hadj.resolve_right (fun h => h2 (h ▸ h1))
      have he₂' : e₂ ∈ G' := Finset.mem_filter.mpr ⟨he₂, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hGsub he₂)).2, h2⟩⟩
      intro hcol
      exact (Finset.mem_sdiff.mp (hc'_list e₂ he₂')).2 (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₁, (hys_mem _).mpr h1⟩, hxeq⟩, hcol⟩))
    · dsimp only [cG]; rw [if_neg h1, if_pos h2]
      have hxeq : e₁.1 = e₂.1 := hadj.resolve_right (fun h => h1 (h.symm ▸ h2))
      have he₁' : e₁ ∈ G' := Finset.mem_filter.mpr ⟨he₁, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hGsub he₁)).2, h1⟩⟩
      intro hcol
      exact (Finset.mem_sdiff.mp (hc'_list e₁ he₁')).2 (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₂, (hys_mem _).mpr h2⟩, hxeq.symm⟩, hcol.symm⟩))
    · dsimp only [cG]; rw [if_neg h1, if_neg h2]
      have he₁' : e₁ ∈ G' := Finset.mem_filter.mpr ⟨he₁, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hGsub he₁)).2, h1⟩⟩
      have he₂' : e₂ ∈ G' := Finset.mem_filter.mpr ⟨he₂, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hGsub he₂)).2, h2⟩⟩
      exact hc'_prop e₁ he₁' e₂ he₂' hne hadj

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

/-- Bounded greedy peeling of `U \ D₀`: produces `Y_skip ⊆ U \ D₀` of size `s ≤ k` with
`2 * ∑_{y ∈ Y_skip} hitB y + s ≤ s * (2 * |D₀| + s)`, such that either `s = k` or every
remaining vertex `y ∈ (U \ D₀) \ Y_skip` has `hitB y ≥ |D₀| + s + 1`. -/
private lemma exists_peel_Yskip_bound {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} (k : ℕ) :
    let F := LU_of L B
    let U := U_of B
    let D0 := D0_of F B
    ∃ Y_skip ⊆ U \ D0,
      Y_skip.card ≤ k ∧
      2 * Y_skip.sum (hitB_of F B) + Y_skip.card ≤ Y_skip.card * (2 * D0.card + Y_skip.card) ∧
      (Y_skip.card = k ∨ ∀ y ∈ (U \ D0) \ Y_skip, D0.card + Y_skip.card + 1 ≤ hitB_of F B y) := by
  intro F U D0
  induction k with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, le_rfl, by simp, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨Y, hYsub, hYle, hYsum, hYend⟩ := ih
    by_cases hdone : ∀ y ∈ (U \ D0) \ Y, D0.card + Y.card + 1 ≤ hitB_of F B y
    · exact ⟨Y, hYsub, by omega, hYsum, Or.inr hdone⟩
    · have hYk : Y.card = k := hYend.resolve_right hdone
      push Not at hdone
      obtain ⟨y, hyrem, hyhit⟩ := hdone
      obtain ⟨hyU1, hynotY⟩ := Finset.mem_sdiff.mp hyrem
      refine ⟨insert y Y, Finset.insert_subset hyU1 hYsub, ?_, ?_, Or.inl ?_⟩
      · rw [Finset.card_insert_of_notMem hynotY]; omega
      · rw [Finset.sum_insert hynotY, Finset.card_insert_of_notMem hynotY]
        have h1 : 2 * hitB_of F B y ≤ 2 * (D0.card + Y.card) := by omega
        have h2 : Y.card * (2 * D0.card + Y.card) + 2 * (D0.card + Y.card) + 1 =
            (Y.card + 1) * (2 * D0.card + (Y.card + 1)) := by ring
        change 2 * (hitB_of F B y + Y.sum (hitB_of F B)) + (Y.card + 1) ≤ _
        omega
      · rw [Finset.card_insert_of_notMem hynotY]; omega

/-- Unconditional structural lower bound: if `|B₀| + |B₁| < |D₀|` and `7 ≤ u ≤ b`, then
`2 * (b - |D₀| + 1) ≤ |F_hit|`, `2 * |F_hit| ≤ (u - |D₀|) * (u - |D₀| - 1)`, and `|D₀| + 6 ≤ u`. -/
private lemma D0_add_six_le_U {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (_hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (hB01_lt : (B0_of (LU_of L B) B).card + (B1_of (LU_of L B) B).card < (D0_of (LU_of L B) B).card) :
    2 * (B.card - (D0_of (LU_of L B) B).card + 1) ≤ (Fhit_of (LU_of L B) B).card ∧
    2 * (Fhit_of (LU_of L B) B).card ≤ ((U_of B).card - (D0_of (LU_of L B) B).card) * ((U_of B).card - (D0_of (LU_of L B) B).card - 1) ∧
    (D0_of (LU_of L B) B).card + 6 ≤ (U_of B).card := by
  set U := U_of B
  set F := LU_of L B
  set D0 := D0_of F B
  have hBpart := card_B_partition (F := F) hdb
  have hFhit : (Fhit_of F B).card = (B1_of F B).card + 2 * (B2_of F B).card := card_Fhit_eq_B1_add_two_B2 hB hlin hdb
  have hD0_le_U : D0.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hFmin : 2 * (B.card - D0.card + 1) ≤ (Fhit_of F B).card := by omega
  have hFmax : 2 * (Fhit_of F B).card ≤ (U.card - D0.card) * (U.card - D0.card - 1) := by
    have h1 := two_mul_card_Fhit_disj_le (B := B) hlin ∅
    change 2 * ((Fhit_of F B).filter (fun a => Disjoint a (∅ : Finset (Fin n)))).card ≤
      ((U \ D0) \ ∅).card * (((U \ D0) \ ∅).card - 1) at h1
    have hf : (Fhit_of F B).filter (fun a => Disjoint a (∅ : Finset (Fin n))) = Fhit_of F B := by simp
    have hs : (U \ D0) \ ∅ = U \ D0 := by simp
    have hU1 : (U \ D0).card + D0.card = U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [hf, hs] at h1
    have hU1eq : (U \ D0).card = U.card - D0.card := by omega
    rw [hU1eq] at h1; exact h1
  have h6 : D0.card + 6 ≤ U.card := by
    set m := U.card - D0.card
    have hm_le : 4 * (m + 1) ≤ m * (m - 1) := by
      have hmb : m ≤ B.card - D0.card := by omega
      omega
    by_contra hlt
    have hm5 : m ≤ 5 := by omega
    interval_cases m <;> omega
  exact ⟨hFmin, hFmax, h6⟩

set_option maxHeartbeats 1600000 in
/-- **Finite-cutoff + top-band closure**: under `C₀ ≠ ∅`, `|B₀| + |B₁| < |D₀|`, `5|C₀| ≤ 3u + 1`,
and `|b| + 1 < (3 * u) / 2`, EVERY instance with `u ≤ 9` (hence ALL `n ≤ 19`) OR
`(u, b) ∈ {(10, 12), (10, 13), (11, 14), (12, 16)}` is `n`-colorable! -/
private theorem close_small_u_and_bands {n : ℕ} (hn : 14 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ 2)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card)
    (hbu : B.card + 1 < 3 * (U_of B).card / 2)
    (hC0_ne : (C0_of (LU_of L B) B).Nonempty)
    (hB01_lt : (B0_of (LU_of L B) B).card + (B1_of (LU_of L B) B).card < (D0_of (LU_of L B) B).card)
    (hband : (U_of B).card ≤ 9 ∨
      ((U_of B).card = 10 ∧ (B.card = 12 ∨ B.card = 13)) ∨
      ((U_of B).card = 11 ∧ B.card = 14) ∨
      ((U_of B).card = 12 ∧ B.card = 16)) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  set U := U_of B with hU_def
  set F := LU_of L B with hF_def
  set D0 := D0_of F B with hD0_def
  obtain ⟨hFmin, hFmax, hD0_6⟩ := D0_add_six_le_U hB hlin hdb hu7 hub hB01_lt
  change 2 * (B.card - D0.card + 1) ≤ (Fhit_of F B).card at hFmin
  change 2 * (Fhit_of F B).card ≤ (U.card - D0.card) * (U.card - D0.card - 1) at hFmax
  change D0.card + 6 ≤ U.card at hD0_6
  obtain ⟨yC, hyC⟩ := hC0_ne
  have hyC_D0 : yC ∈ D0 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyC).1, (Finset.mem_filter.mp hyC).2.1⟩
  have hD0_pos : 1 ≤ D0.card := Finset.card_pos.mpr ⟨yC, hyC_D0⟩
  have hD0_sub_U : D0 ⊆ U := Finset.filter_subset _ _
  have hU1_card : (U \ D0).card = U.card - D0.card := by
    have := Finset.card_sdiff_add_card_eq_card hD0_sub_U; omega
  let s_bad : ℕ :=
    if U.card ≤ 7 then 1
    else if U.card = 8 then (if D0.card = 1 then 2 else 1)
    else if U.card ≤ 10 then max 1 (4 - D0.card)
    else if U.card = 11 then (if D0.card ≤ 2 then 3 else 2)
    else (if D0.card ≤ 2 then 4 else if D0.card = 3 then 3 else 1)
  obtain ⟨Y_skip, hYskip_sub, hYskip_le, hYskip_sum, hYskip_end⟩ := exists_peel_Yskip_bound (L := L) (B := B) s_bad
  change Y_skip ⊆ U \ D0 at hYskip_sub
  change 2 * Y_skip.sum (hitB_of F B) + Y_skip.card ≤ Y_skip.card * (2 * D0.card + Y_skip.card) at hYskip_sum
  change Y_skip.card = s_bad ∨ ∀ y ∈ (U \ D0) \ Y_skip, D0.card + Y_skip.card + 1 ≤ hitB_of F B y at hYskip_end
  -- Note: card_Fhit_le_rem_pairs_add_skip gives 2*|Fhit| ≤ rem*(rem-1) + 2*sum!
  have hFhit_skip : 2 * (Fhit_of F B).card + Y_skip.card ≤
      ((U \ D0) \ Y_skip).card * (((U \ D0) \ Y_skip).card - 1) +
        Y_skip.card * (2 * D0.card + Y_skip.card) := by
    have h1 := card_Fhit_le_rem_pairs_add_skip (B := B) hlin Y_skip
    change (Fhit_of F B).card ≤ ((U \ D0) \ Y_skip).card * (((U \ D0) \ Y_skip).card - 1) / 2 +
      Y_skip.sum (hitB_of F B) at h1
    omega
  have hrem_card : ((U \ D0) \ Y_skip).card = U.card - D0.card - Y_skip.card := by
    have := Finset.card_sdiff_add_card_eq_card hYskip_sub; omega
  rw [hrem_card] at hFhit_skip
  -- Establish (u, b, d0, s) exact arithmetic bounds for ALL 12 bands!
  have hnot_sbad : Y_skip.card ≠ s_bad := by
    intro hs_eq
    have h4 : 4 * (B.card - D0.card + 1) + Y_skip.card ≤
        (U.card - D0.card - Y_skip.card) * (U.card - D0.card - Y_skip.card - 1) +
          Y_skip.card * (2 * D0.card + Y_skip.card) := by omega
    rw [hs_eq] at h4
    rcases hband with hu9 | ⟨hu10, hb10⟩ | ⟨hu11, hb11⟩ | ⟨hu12, hb12⟩
    · have hu_rng : U.card = 7 ∨ U.card = 8 ∨ U.card = 9 := by omega
      rcases hu_rng with hu | hu | hu
      · have hb_rng : B.card = 7 ∨ B.card = 8 := by omega
        have hd_eq : D0.card = 1 := by omega
        rcases hb_rng with hb | hb <;> simp [s_bad, hu, hb, hd_eq] at h4
      · have hb_rng : B.card = 8 ∨ B.card = 9 ∨ B.card = 10 := by omega
        have hd_rng : D0.card = 1 ∨ D0.card = 2 := by omega
        rcases hb_rng with hb | hb | hb <;> rcases hd_rng with hd | hd <;> simp [s_bad, hu, hb, hd] at h4 hFmax hFmin <;> omega
      · have hb_rng : B.card = 9 ∨ B.card = 10 ∨ B.card = 11 := by omega
        have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 := by omega
        rcases hb_rng with hb | hb | hb <;> rcases hd_rng with hd | hd | hd <;> simp [s_bad, hu, hb, hd] at h4 hFmax hFmin <;> omega
    · have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 ∨ D0.card = 4 := by omega
      rcases hb10 with hb | hb <;> rcases hd_rng with hd | hd | hd | hd <;> simp [s_bad, hu10, hb, hd] at h4 hFmax hFmin <;> omega
    · have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 ∨ D0.card = 4 ∨ D0.card = 5 := by omega
      rcases hd_rng with hd | hd | hd | hd | hd <;> simp [s_bad, hu11, hb11, hd] at h4 hFmax hFmin <;> omega
    · have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 ∨ D0.card = 4 ∨ D0.card = 5 ∨ D0.card = 6 := by omega
      rcases hd_rng with hd | hd | hd | hd | hd | hd <;> simp [s_bad, hu12, hb12, hd] at h4 hFmax hFmin <;> omega
  have hrem_hit_skip : ∀ y ∈ (U \ D0) \ Y_skip, D0.card + Y_skip.card + 1 ≤ hitB_of F B y :=
    hYskip_end.resolve_left hnot_sbad
  let Y_pre := D0 ∪ Y_skip
  have hdisj_DY : Disjoint D0 Y_skip := Finset.disjoint_left.mpr fun y hyD hyS => (Finset.mem_sdiff.mp (hYskip_sub hyS)).2 hyD
  have hYsub : Y_pre ⊆ U := Finset.union_subset hD0_sub_U (hYskip_sub.trans Finset.sdiff_subset)
  have hD0sub : D0 ⊆ Y_pre := Finset.subset_union_left
  have hYcard : Y_pre.card = D0.card + Y_skip.card := Finset.card_union_of_disjoint hdisj_DY
  have hUrem_eq : U \ Y_pre = (U \ D0) \ Y_skip := by
    ext y; simp only [Y_pre, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hrem_hit : ∀ y ∈ U \ Y_pre, Y_pre.card + 1 ≤ hitB_of F B y := fun y hy => by
    rw [hYcard]; exact hrem_hit_skip y (hUrem_eq ▸ hy)
  -- Define Z₁ and S = Z₁ (∪ {yC} if need_head)!
  let K := (U \ D0).card / 2
  let Z1 := (U \ Y_pre).filter (fun y => hitB_of F B y = Y_pre.card + 1 ∧ (T_of F y).card = U.card - 1)
  let S := if 2 ≤ Y_pre.card ∧ B.card < 2 * Y_pre.card + K then insert yC Z1 else Z1
  -- Double-counting bound on Z1.card:
  -- 8*(B.card - D0.card + 1) + s ≤ s*(2*d0 + s) + 2*(Z1.card*(r+1)) + 2*((rem - Z1.card)*(u - d0 - 1))
  have hUrem_c : (U \ Y_pre).card = U.card - D0.card - Y_skip.card := by rw [hUrem_eq, hrem_card]
  have hZ1_ineq : 8 * (B.card - D0.card + 1) + Y_skip.card ≤
      Y_skip.card * (2 * D0.card + Y_skip.card) +
        2 * (Z1.card * (D0.card + Y_skip.card + 1)) +
        2 * ((U.card - D0.card - Y_skip.card - Z1.card) * (U.card - D0.card - 1)) := by
    have h2F : 2 * (Fhit_of F B).card ≤ (U \ D0).sum (hitB_of F B) := two_mul_Fhit_le_sum_hitB (L := L) (B := B)
    have hsum_U1 : (U \ D0).sum (hitB_of F B) = ((U \ D0) \ Y_skip).sum (hitB_of F B) + Y_skip.sum (hitB_of F B) :=
      (Finset.sum_sdiff hYskip_sub).symm
    have hZ1_sub : Z1 ⊆ U \ Y_pre := Finset.filter_subset _ _
    have hsum_rem : (U \ Y_pre).sum (hitB_of F B) = ((U \ Y_pre) \ Z1).sum (hitB_of F B) + Z1.sum (hitB_of F B) :=
      (Finset.sum_sdiff hZ1_sub).symm
    have hsum_Z1 : Z1.sum (hitB_of F B) = Z1.card * (D0.card + Y_skip.card + 1) := by
      calc Z1.sum (hitB_of F B) = Z1.sum (fun _ => D0.card + Y_skip.card + 1) :=
            Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2.1, hYcard]
        _ = Z1.card * (D0.card + Y_skip.card + 1) := by simp
    have hsum_rest : ((U \ Y_pre) \ Z1).sum (hitB_of F B) ≤
        ((U \ Y_pre) \ Z1).card * (U.card - D0.card - 1) := by
      calc ((U \ Y_pre) \ Z1).sum (hitB_of F B)
          ≤ ((U \ Y_pre) \ Z1).sum (fun _ => U.card - D0.card - 1) :=
            Finset.sum_le_sum fun y hy => by
              have hyU1 : y ∈ U \ D0 := (Finset.mem_sdiff.mp (hUrem_eq ▸ (Finset.mem_sdiff.mp hy).1)).1
              have hle := hitB_le_U_sdiff_D0_sub_one hlin hcov hyU1
              change hitB_of F B y ≤ (U \ D0).card - 1 at hle
              rw [hU1_card] at hle; exact hle
        _ = ((U \ Y_pre) \ Z1).card * (U.card - D0.card - 1) := by simp
    have hremZ1_card : ((U \ Y_pre) \ Z1).card = U.card - D0.card - Y_skip.card - Z1.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hZ1_sub
      omega
    rw [hremZ1_card] at hsum_rest
    have hsum_eq : (U \ Y_pre).sum (hitB_of F B) = ((U \ D0) \ Y_skip).sum (hitB_of F B) := by rw [hUrem_eq]
    omega
  have hZ1_le_rem : Z1.card ≤ U.card - D0.card - Y_skip.card := by
    have h1 : Z1.card ≤ (U \ Y_pre).card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Verify ALL arithmetic conditions across the 12 bands in ONE unified block!
  have harith : 4 ≤ B.card - Y_pre.card ∧
      (B0_of F B).card ≤ (U \ Y_pre).card ∧
      D0.card ≤ B.card - Y_pre.card ∧
      Y_skip.card ≤ B.card - U.card + 2 ∧
      (Y_pre.card = 1 ∨ 2 * Y_pre.card + K ≤ B.card + 1) ∧
      (U.card + 2 ≤ B.card ∨ D0.card = 1 ∨ Y_skip.card = 0 ∨ (D0.card = 2 ∧ Y_skip.card ≤ B.card - U.card + 1)) ∧
      S.card ≤ U.card - Y_pre.card - 2 := by
    have hS_le : S.card ≤ Z1.card + (if 2 ≤ D0.card + Y_skip.card ∧ B.card < 2 * (D0.card + Y_skip.card) + K then 1 else 0) := by
      dsimp only [S]; rw [hYcard]; split_ifs
      · exact Finset.card_insert_le _ _
      · omega
    have h4 : 4 * (B.card - D0.card + 1) + Y_skip.card ≤
        (U.card - D0.card - Y_skip.card) * (U.card - D0.card - Y_skip.card - 1) +
          Y_skip.card * (2 * D0.card + Y_skip.card) := by omega
    have hKeq : K = (U.card - D0.card) / 2 := by dsimp only [K]; rw [hU1_card]
    rw [hYcard, hUrem_c, hKeq]
    rw [hKeq] at hS_le
    set s := Y_skip.card
    have hs_lt : s < s_bad := by omega
    rcases hband with hu9 | ⟨hu10, hb10⟩ | ⟨hu11, hb11⟩ | ⟨hu12, hb12⟩
    · have hu_rng : U.card = 7 ∨ U.card = 8 ∨ U.card = 9 := by omega
      rcases hu_rng with hu | hu | hu
      · have hb_rng : B.card = 7 ∨ B.card = 8 := by omega
        have hd_eq : D0.card = 1 := by omega
        have hs_eq : s = 0 := by simp [s_bad, hu, hd_eq] at hs_lt; omega
        rcases hb_rng with hb | hb <;> simp [hu, hb, hd_eq, hs_eq] at h4 hZ1_ineq hZ1_le_rem hS_le ⊢ <;> omega
      · have hb_rng : B.card = 8 ∨ B.card = 9 ∨ B.card = 10 := by omega
        have hd_rng : D0.card = 1 ∨ D0.card = 2 := by omega
        rcases hb_rng with hb | hb | hb <;> rcases hd_rng with hd | hd
        all_goals
          simp [s_bad, hu, hb, hd] at hs_lt h4 hFmax hFmin hZ1_ineq hZ1_le_rem hS_le ⊢
          have hs_rng : s = 0 ∨ s = 1 := by omega
          rcases hs_rng with hs | hs <;> simp [hs] at hs_lt h4 hZ1_ineq hZ1_le_rem hS_le ⊢ <;> omega
      · have hb_rng : B.card = 9 ∨ B.card = 10 ∨ B.card = 11 := by omega
        have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 := by omega
        rcases hb_rng with hb | hb | hb <;> rcases hd_rng with hd | hd | hd
        all_goals
          simp [s_bad, hu, hb, hd] at hs_lt h4 hFmax hFmin hZ1_ineq hZ1_le_rem hS_le ⊢
          have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs_rng with hs | hs | hs <;> simp [hs] at hs_lt h4 hZ1_ineq hZ1_le_rem hS_le ⊢ <;> omega
    · have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 ∨ D0.card = 4 := by omega
      rcases hb10 with hb | hb <;> rcases hd_rng with hd | hd | hd | hd
      all_goals
        simp [s_bad, hu10, hb, hd] at hs_lt h4 hFmax hFmin hZ1_ineq hZ1_le_rem hS_le ⊢
        have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs_rng with hs | hs | hs <;> simp [hs] at hs_lt h4 hZ1_ineq hZ1_le_rem hS_le ⊢ <;> omega
    · have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 ∨ D0.card = 4 ∨ D0.card = 5 := by omega
      rcases hd_rng with hd | hd | hd | hd | hd
      all_goals
        simp [s_bad, hu11, hb11, hd] at hs_lt h4 hFmax hFmin hZ1_ineq hZ1_le_rem hS_le ⊢
        have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs_rng with hs | hs | hs <;> simp [hs] at hs_lt h4 hZ1_ineq hZ1_le_rem hS_le ⊢ <;> omega
    · have hd_rng : D0.card = 1 ∨ D0.card = 2 ∨ D0.card = 3 ∨ D0.card = 4 ∨ D0.card = 5 ∨ D0.card = 6 := by omega
      rcases hd_rng with hd | hd | hd | hd | hd | hd
      all_goals
        simp [s_bad, hu12, hb12, hd] at hs_lt h4 hFmax hFmin hZ1_ineq hZ1_le_rem hS_le ⊢
        have hs_rng : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hs_rng with hs | hs | hs | hs <;> simp [hs] at hs_lt h4 hZ1_ineq hZ1_le_rem hS_le ⊢ <;> omega
  obtain ⟨hd'_ge4, hB0_le_rem, hD0_le_d', hs_bnd, hhall, hmode_raw, hS_deg⟩ := harith
  -- Construct matching M ⊆ H₂ covering S via exists_matching_covering_small_S!
  have hS_sub_U : S ⊆ U := by
    dsimp only [S]; split_ifs
    · exact Finset.insert_subset (hD0_sub_U hyC_D0) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hH2_sub : ∀ e ∈ H2_of L B, e.card = 2 ∧ e ⊆ U := fun e he =>
    ⟨(Finset.mem_filter.mp he).2, fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp (pair_mem_H2_disjoint he) hw)⟩
  obtain ⟨M, hMH, hMpd, hMcov⟩ := exists_matching_covering_small_S U S (H2_of L B) hS_sub_U hH2_sub (fun z hz => by
    have hz_in : z = yC ∨ z ∈ Z1 := by
      dsimp only [S] at hz; split_ifs at hz
      · exact Finset.mem_insert.mp hz
      · exact Or.inr hz
    rcases hz_in with hzy | hzZ1
    · rw [hzy]
      have hT := (Finset.mem_filter.mp hyC).2.2
      have h0 := (Finset.mem_filter.mp hyC).2.1
      have hdeg := deg_H2_of_T_eq_u_sub_one hlin hcov (hD0_sub_U hyC_D0) hT
      change (U.filter (fun w => w ≠ yC ∧ ({yC, w} : Finset (Fin n)) ∈ H2_of L B)).card = U.card - 1 - hitB_of F B yC at hdeg
      omega
    · obtain ⟨hzUrem, hzhit, hzT⟩ := Finset.mem_filter.mp hzZ1
      have hzU := (Finset.mem_sdiff.mp hzUrem).1
      have hdeg := deg_H2_of_T_eq_u_sub_one hlin hcov hzU hzT
      change (U.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H2_of L B)).card = U.card - 1 - hitB_of F B z at hdeg
      omega)
  -- Convert hmode_raw to the exact hmode hypothesis of close_by_Ypre!
  have hmode : (U.card + 2 ≤ B.card ∨ (B0_of F B = ∅ ∧
      (B1_of F B = ∅ ∨ Y_pre.card - D0.card ≤ B.card - U.card + 1))) ∨
      (B1_of F B = ∅ ∨ Y_pre = D0) := by
    rcases hmode_raw with hgap | hd1 | hs0 | ⟨hd2, hs1⟩
    · exact Or.inl (Or.inl hgap)
    · have h0 : B0_of F B = ∅ := Finset.card_eq_zero.mp (by omega)
      have h1 : B1_of F B = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Or.inr (Or.inl h1)
    · have hYe : Y_skip = ∅ := Finset.card_eq_zero.mp hs0
      exact Or.inr (Or.inr (by simp [Y_pre, hYe]))
    · by_cases hB0 : B0_of F B = ∅
      · exact Or.inl (Or.inr ⟨hB0, Or.inr (by rw [hYcard]; omega)⟩)
      · have hB0_pos : 1 ≤ (B0_of F B).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)
        have hB1 : B1_of F B = ∅ := Finset.card_eq_zero.mp (by omega)
        exact Or.inr (Or.inl hB1)
  exact close_by_Ypre hn L B hB hsize hlin hcov hdb hu7 hub hB01_lt Y_pre hYsub hD0sub
    (by rw [hYcard]; omega) hd'_ge4 hB0_le_rem hD0_le_d' hrem_hit
    (by change Y_pre.card - D0.card ≤ B.card - U.card + 2; rw [hYcard]; omega)
    hhall M hMH hMpd
    (fun y hy hhit hT => hMcov (by
      have hyZ : y ∈ Z1 := Finset.mem_filter.mpr ⟨hy, hhit, hT⟩
      dsimp only [S]; split_ifs; exact Finset.mem_insert_of_mem hyZ; exact hyZ))
    (fun hneed => ⟨yC, hD0sub hyC_D0, Or.inr (hMcov (by
      dsimp only [S]; rw [if_pos hneed]; exact Finset.mem_insert_self _ _))⟩)
    hmode

end E19PairwiseBCollision

/-! Part 4: Final OMA reduction `OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1`. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

open Finset
open scoped Classical

/-- H1: Single-isolated-vertex 2-regular `b`-incidence leaf (`|D₀(b)| = |C₀(b)| = 1`,
`∀ x ∈ b, deg_{LU(b)}(x) = 2`, `20 ≤ n`, `10 ≤ u`, `|b| + 1 < 3u / 2`,
excluding top bands `(10, 12), (10, 13), (11, 14), (12, 16)`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let D0 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
      let C0 := D0.filter (fun y => (LU.filter (fun a => y ∈ a)).card = U.card - 1)
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card = 2) ∧
      b.card + 1 < (3 * U.card) / 2 ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card ∧ D0.card = 1 ∧ C0.card = 1 ∧
      ¬ ((U.card = 10 ∧ (b.card = 12 ∨ b.card = 13)) ∨
        (U.card = 11 ∧ b.card = 14) ∨ (U.card = 12 ∧ b.card = 16))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Multi-isolated-vertex leaf (`2 ≤ |D₀(b)|`, `|D₀(b)| + 6 ≤ u`, `1 ≤ |C₀(b)|`,
`5 * |C₀(b)| ≤ 3u + 1`, `|B₀(b) ∪ B₁(b)| < |D₀(b)|`, `20 ≤ n`, `10 ≤ u`, `|b| + 1 < 3u / 2`,
excluding top bands `(10, 12), (10, 13), (11, 14), (12, 16)`). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ x ∈ b, 2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter (fun e => x ∈ e)).card) →
    (∃ b ∈ L,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let D0 := U.filter (fun y => (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card = 0)
      let C0 := D0.filter (fun y => (LU.filter (fun a => y ∈ a)).card = U.card - 1)
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ 2) ∧
      b.card + 1 < (3 * U.card) / 2 ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧
      b.card + 1 ≤ LU.card ∧ 2 ≤ D0.card ∧ D0.card + 6 ≤ U.card ∧
      1 ≤ C0.card ∧ 5 * C0.card ≤ 3 * U.card + 1 ∧
      (b.filter (fun x => (LU.filter (fun e => x ∈ e)).card ≤ 1)).card < D0.card ∧
      ¬ ((U.card = 10 ∧ (b.card = 12 ∨ b.card = 13)) ∨
        (U.card = 11 ∧ b.card = 14) ∨ (U.card = 12 ∧ b.card = 16))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.H2 := by
  intro h1 h2 n L hn14 hsize hlin hcov hcore hnoNear hall_ge2
  rintro ⟨B, hB, h2B, hdb, hbu, hspan, hLUcard⟩
  have hUn : (E19PairwiseBCollision.U_of B).card + B.card = n :=
    E19PairwiseBCollision.card_U_add_card_B B
  have hUeq : (Finset.univ \ B).card = n - B.card := by
    have h1 : (Finset.univ \ B).card + B.card = n := hUn; omega
  have hu7 : 7 ≤ (E19PairwiseBCollision.U_of B).card := by
    by_contra hlt; exact hnoNear ⟨B, hB, by omega⟩
  have hub : (E19PairwiseBCollision.U_of B).card ≤ B.card := by omega
  have hx2_ex : ∃ x ∈ B, 2 ≤ (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) x).card :=
    hall_ge2 B hB h2B
  -- 1. Close if C₀(B) = ∅ (Theorem 1)
  by_cases hC0_empty : E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B = ∅
  · exact E19PairwiseBCollision.close_C0_empty hn14 L B hB hsize hlin hcov hdb hx2_ex hu7 hub hC0_empty
  have hC0_ne : (E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hC0_empty
  -- 2. Close if |D₀(B)| ≤ |B₀(B)| + |B₁(B)| (Theorem 2)
  by_cases hB01 : (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card ≤
      (E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B).card +
      (E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B).card
  · exact E19PairwiseBCollision.close_B01_ge_D0 hn14 L B hB hsize hlin hcov hdb hx2_ex hu7 hub hB01
  have hB01_lt : (E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B).card +
      (E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B).card <
      (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card := by omega
  -- 3. Close if 3 * u + 2 ≤ 5 * |C₀(B)| (Theorem 3)
  by_cases h5C0 : 3 * (E19PairwiseBCollision.U_of B).card + 2 ≤
      5 * (E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B).card
  · exact E19PairwiseBCollision.close_large_C0 hn14 L B hB hsize hlin hcov hdb hx2_ex hu7 hub h5C0
  -- 4. Close if u ≤ 9 (hence all n ≤ 19) or top band (10,12),(10,13),(11,14),(12,16) (Theorem 4)
  by_cases hband : (E19PairwiseBCollision.U_of B).card ≤ 9 ∨
      ((E19PairwiseBCollision.U_of B).card = 10 ∧ (B.card = 12 ∨ B.card = 13)) ∨
      ((E19PairwiseBCollision.U_of B).card = 11 ∧ B.card = 14) ∨
      ((E19PairwiseBCollision.U_of B).card = 12 ∧ B.card = 16)
  · exact E19PairwiseBCollision.close_small_u_and_bands hn14 L B hB hsize hlin hcov hdb hu7 hub
      (by omega) hC0_ne hB01_lt hband
  -- Now 10 ≤ u ≤ B.card, so 20 ≤ n, and |D₀| + 6 ≤ u!
  have hu10 : 10 ≤ (E19PairwiseBCollision.U_of B).card := by omega
  have hn20 : 20 ≤ n := by omega
  have hD0_6 : (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card + 6 ≤
      (E19PairwiseBCollision.U_of B).card :=
    (E19PairwiseBCollision.D0_add_six_le_U hB hlin hdb hu7 hub hB01_lt).2.2
  have hC0_sub_D0 : E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B ⊆
      E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B := fun y hy => by
    obtain ⟨hyU, hy0, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyU, hy0⟩
  have hC0_pos : 1 ≤ (E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B).card :=
    Finset.card_pos.mpr hC0_ne
  have hC0_le_D0 : (E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B).card ≤
      (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card :=
    Finset.card_le_card hC0_sub_D0
  have hC0_filter_eq : (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).filter (fun y =>
      (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) y).card =
        (E19PairwiseBCollision.U_of B).card - 1) =
      E19PairwiseBCollision.C0_of (E19PairwiseBCollision.LU_of L B) B := by
    ext y
    simp only [Finset.mem_filter, E19PairwiseBCollision.D0_of, E19PairwiseBCollision.C0_of]
    tauto
  have hnot_top : ¬ (((E19PairwiseBCollision.U_of B).card = 10 ∧ (B.card = 12 ∨ B.card = 13)) ∨
      ((E19PairwiseBCollision.U_of B).card = 11 ∧ B.card = 14) ∨
      ((E19PairwiseBCollision.U_of B).card = 12 ∧ B.card = 16)) := fun h => hband (Or.inr h)
  -- 5. Split on |D₀(B)| = 1 (H1) vs 2 ≤ |D₀(B)| (H2)!
  by_cases hD0_1 : (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card = 1
  · have hB0_0 : (E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B).card = 0 := by omega
    have hB1_0 : (E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B).card = 0 := by omega
    have hreg2 : ∀ x ∈ B, (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun e => x ∈ e)).card = 2 := by
      intro x hx
      have hle := hdb x hx
      have hne0 : (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun e => x ∈ e)).card ≠ 0 := fun h0 => by
        have hin : x ∈ E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B := Finset.mem_filter.mpr ⟨hx, h0⟩
        have := Finset.card_pos.mpr ⟨x, hin⟩; omega
      have hne1 : (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter (fun e => x ∈ e)).card ≠ 1 := fun h1' => by
        have hin : x ∈ E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B := Finset.mem_filter.mpr ⟨hx, h1'⟩
        have := Finset.card_pos.mpr ⟨x, hin⟩; omega
      omega
    have hC0_1 : ((E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).filter (fun y =>
        (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) y).card =
          (E19PairwiseBCollision.U_of B).card - 1)).card = 1 := by
      rw [hC0_filter_eq]; omega
    exact h1 n L hn20 hsize hlin hcov hcore hnoNear hall_ge2
      ⟨B, hB, h2B, hu10, hreg2, by rw [hUeq]; exact hbu, fun a ha => by rw [hUeq]; exact hspan a ha, hLUcard, hD0_1, hC0_1, hnot_top⟩
  · have hB01_eq : (B.filter (fun x => (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter
        (fun e => x ∈ e)).card ≤ 1)).card =
        (E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B).card +
        (E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B).card := by
      have hun : B.filter (fun x => (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter
          (fun e => x ∈ e)).card ≤ 1) =
          E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B ∪
          E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B := by
        ext x
        rw [Finset.mem_union, Finset.mem_filter]
        dsimp only [E19PairwiseBCollision.B0_of, E19PairwiseBCollision.B1_of]
        rw [Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hxB, hle⟩
          by_cases h0 : (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) x).card = 0
          · exact Or.inl ⟨hxB, h0⟩
          · exact Or.inr ⟨hxB, by change (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) x).card ≤ 1 at hle; omega⟩
        · intro h
          rcases h with ⟨hxB, h0⟩ | ⟨hxB, h1'⟩
          · exact ⟨hxB, by change (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) x).card ≤ 1; omega⟩
          · exact ⟨hxB, by change (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) x).card ≤ 1; omega⟩
      have hdisj : Disjoint (E19PairwiseBCollision.B0_of (E19PairwiseBCollision.LU_of L B) B)
          (E19PairwiseBCollision.B1_of (E19PairwiseBCollision.LU_of L B) B) :=
        Finset.disjoint_left.mpr fun x h0 h1' => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1').2; omega
      rw [hun, Finset.card_union_of_disjoint hdisj]
    have hD0_ge2 : 2 ≤ (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card := by omega
    have hC0_pos' : 1 ≤ ((E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).filter (fun y =>
        (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) y).card =
          (E19PairwiseBCollision.U_of B).card - 1)).card := by
      rw [hC0_filter_eq]; exact hC0_pos
    have h5C0' : 5 * ((E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).filter (fun y =>
        (E19PairwiseBCollision.T_of (E19PairwiseBCollision.LU_of L B) y).card =
          (E19PairwiseBCollision.U_of B).card - 1)).card ≤ 3 * (E19PairwiseBCollision.U_of B).card + 1 := by
      rw [hC0_filter_eq]; omega
    have hB01_lt' : (B.filter (fun x => (((L.erase B).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card)).filter
        (fun e => x ∈ e)).card ≤ 1)).card <
        (E19PairwiseBCollision.D0_of (E19PairwiseBCollision.LU_of L B) B).card := by omega
    exact h2 n L hn20 hsize hlin hcov hcore hnoNear hall_ge2
      ⟨B, hB, h2B, hu10, hdb, by rw [hUeq]; exact hbu, fun a ha => by rw [hUeq]; exact hspan a ha, hLUcard,
        hD0_ge2, hD0_6, hC0_pos', h5C0', hB01_lt', hnot_top⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1
