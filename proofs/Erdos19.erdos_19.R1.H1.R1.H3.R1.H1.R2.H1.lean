import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2

/-! The simple-incidence case, using a reserved matching and a kernel orientation. -/

open Finset
open scoped Classical

namespace E19SimpleIncidence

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

private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e => e.1 = x)

private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e => e.2 = y)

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
  change v = x at hv
  change w = y at hw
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
  change v = x at hv
  change w = y at hw
  simpa [hv, hw] using hp

private theorem enlarge {α : Type*} [DecidableEq α]
    {S T : Finset α} {k : ℕ} (hST : S ⊆ T) (hS : S.card ≤ k) (hT : k ≤ T.card) :
    ∃ W, S ⊆ W ∧ W ⊆ T ∧ W.card = k := by
  have hh := Finset.card_sdiff_add_card_eq_card hST
  obtain ⟨Q, hQ, hc⟩ := Finset.exists_subset_card_eq
    (show k - S.card ≤ (T \ S).card by omega)
  have hd : Disjoint S Q := Finset.disjoint_left.mpr fun _ hz hq =>
    (Finset.mem_sdiff.mp (hQ hq)).2 hz
  refine ⟨S ∪ Q, Finset.subset_union_left,
    Finset.union_subset hST (hQ.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hd, hc]
  omega

private theorem rectangle_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (h : X.card = Y.card) :
    ∃ M ⊆ X ×ˢ Y,
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f) ∧
      (∀ x ∈ X, ∃ e ∈ M, e.1 = x) ∧
      (∀ y ∈ Y, ∃ e ∈ M, e.2 = y) := by
  let eqv : X ≃ Y := X.equivFin.trans ((Equiv.cast (congrArg Fin h)).trans Y.equivFin.symm)
  let fn (x : X) : α × β := (x.1, (eqv x).1)
  let M := X.attach.image fn
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨x.2, (eqv x).2⟩
  · intro e he f hf hne ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf
    apply hne
    apply congrArg fn
    rcases ha with ha | ha
    · exact Subtype.ext ha
    · exact eqv.injective (Subtype.ext ha)
  · intro x hx
    exact ⟨fn ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · intro y hy
    let x := eqv.symm ⟨y, hy⟩
    exact ⟨fn x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩, by simp [fn, x]⟩

set_option maxHeartbeats 1000000 in
private theorem color_grid {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β]
    (X : Finset α) (Y : Finset β) (E : Finset (α × β)) (hE : E ⊆ X ×ˢ Y)
    (hYX : Y.card ≤ X.card) (hd : 2 ≤ X.card)
    (defaultColor : γ) (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, X.card - 1 ≤ (lists e).card)
    (hshort : ∀ e ∈ E, (lists e).card < X.card →
      (row E e.1).card < X.card ∧ (col E e.2).card < X.card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  let d := X.card
  let A := X.filter (fun x => (row E x).card = d)
  let D := Y.filter (fun y => (col E y).card = d)
  have hA : A ⊆ X := Finset.filter_subset _ _
  have hD : D ⊆ Y := Finset.filter_subset _ _
  have hAall : ∀ x ∈ A, ∀ y ∈ Y, (x, y) ∈ E := by
    intro x hx y hy
    have h := (Finset.mem_filter.mp hx).2
    have hb := (row_bound hE x).1
    exact (row_bound hE x).2 (by omega) y hy
  have hDall : ∀ y ∈ D, ∀ x ∈ X, (x, y) ∈ E :=
    fun y hy x hx => (col_bound hE y).2 (Finset.mem_filter.mp hy).2 x hx
  have hm : ∃ (M : Finset (α × β)) (low : Bool), M ⊆ E ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f) ∧
      (∀ x ∈ A, ∃ e ∈ M, e.1 = x) ∧
      (∀ y ∈ D, ∃ e ∈ M, e.2 = y) ∧
      (∀ e ∈ M, if low then e.1 ∈ A else e.2 ∈ D) := by
    by_cases hle : A.card ≤ D.card
    · obtain ⟨W, hAW, hWX, hc⟩ := enlarge hA hle
        ((Finset.card_le_card hD).trans hYX)
      obtain ⟨M, hM, hmi, hmx, hmy⟩ := rectangle_matching W D hc
      exact ⟨M, false, fun e he => hDall e.2 (Finset.mem_product.mp (hM he)).2
        e.1 (hWX (Finset.mem_product.mp (hM he)).1), hmi,
        fun x hx => hmx x (hAW hx), hmy,
        fun e he => (Finset.mem_product.mp (hM he)).2⟩
    · have hpos : 0 < A.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hb := (row_bound hE x).1
      have hx' := (Finset.mem_filter.mp hx).2
      have hAY : A.card ≤ Y.card := (Finset.card_le_card hA).trans (by omega)
      obtain ⟨W, hDW, hWY, hc⟩ := enlarge hD (by omega) hAY
      obtain ⟨M, hM, hmi, hmx, hmy⟩ := rectangle_matching A W hc.symm
      exact ⟨M, true, fun e he => hAall e.1 (Finset.mem_product.mp (hM he)).1
        e.2 (hWY (Finset.mem_product.mp (hM he)).2), hmi, hmx,
        fun y hy => hmy y (hDW hy), fun e he => (Finset.mem_product.mp (hM he)).1⟩
  obtain ⟨M, low, hM, hmi, hmx, hmy, hside⟩ := hm
  let R := E \ M
  have hrL : ∀ x, (row R x).card ≤ d - 1 := by
    intro x
    have hle := (row_bound hE x).1
    have hsub : row R x ⊆ row E x :=
      Finset.filter_subset_filter _ (Finset.sdiff_subset : R ⊆ E)
    have hc := Finset.card_le_card hsub
    by_cases hh : (row E x).card = d
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (row E x).card by omega)
      obtain ⟨heE, hex⟩ := Finset.mem_filter.mp he
      have hxX : x ∈ X := hex ▸ (Finset.mem_product.mp (hE heE)).1
      obtain ⟨f, hf, hfx⟩ := hmx x (Finset.mem_filter.mpr ⟨hxX, hh⟩)
      have hfrow : f ∈ row E x := Finset.mem_filter.mpr ⟨hM hf, hfx⟩
      have hsub' : row R x ⊆ (row E x).erase f := by
        intro g hg
        refine Finset.mem_erase.mpr ⟨?_, hsub hg⟩
        rintro rfl
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2 hf
      have hc' := Finset.card_le_card hsub'
      rwa [Finset.card_erase_of_mem hfrow, hh] at hc'
    · omega
  have hrR : ∀ y, (col R y).card ≤ d - 1 := by
    intro y
    have hle := (col_bound hE y).1
    have hsub : col R y ⊆ col E y :=
      Finset.filter_subset_filter _ (Finset.sdiff_subset : R ⊆ E)
    have hc := Finset.card_le_card hsub
    by_cases hh : (col E y).card = d
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (col E y).card by omega)
      obtain ⟨heE, hey⟩ := Finset.mem_filter.mp he
      have hyY : y ∈ Y := hey ▸ (Finset.mem_product.mp (hE heE)).2
      obtain ⟨f, hf, hfy⟩ := hmy y (Finset.mem_filter.mpr ⟨hyY, hh⟩)
      have hfcol : f ∈ col E y := Finset.mem_filter.mpr ⟨hM hf, hfy⟩
      have hsub' : col R y ⊆ (col E y).erase f := by
        intro g hg
        refine Finset.mem_erase.mpr ⟨?_, hsub hg⟩
        rintro rfl
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2 hf
      have hc' := Finset.card_le_card hsub'
      rwa [Finset.card_erase_of_mem hfcol, hh] at hc'
    · omega
  obtain ⟨c, hcL, hcR⟩ := E19AsympBlock.bipartite_edge_coloring R (d - 1) hrL hrR
  let z : ℕ := if low then 0 else d - 1
  let shift : ℕ := if low then 1 else 0
  let rank (e : α × β) : ℕ :=
    if e ∈ M then z else if h : e ∈ R then (c ⟨e, h⟩).val + shift else 0
  have hz : z < d := by cases low <;> simp [z] <;> omega
  have hrankM : ∀ e ∈ M, rank e = z := fun e he => by simp [rank, he]
  have hrankR : ∀ e (he : e ∈ R), rank e = (c ⟨e, he⟩).val + shift := by
    intro e he
    simp [rank, he, (Finset.mem_sdiff.mp he).2]
  have hrankR' : ∀ e ∈ R, rank e < d ∧ rank e ≠ z := by
    intro e he
    rw [hrankR e he]
    have hb := (c ⟨e, he⟩).isLt
    cases low <;> simp [z, shift] <;> omega
  have hrank : ∀ e ∈ E, rank e < d := by
    intro e he
    by_cases h : e ∈ M
    · rwa [hrankM e h]
    · exact (hrankR' e (Finset.mem_sdiff.mpr ⟨he, h⟩)).1
  have hproper : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → rank e ≠ rank f := by
    intro e he f hf hne ha hEq
    by_cases hem : e ∈ M <;> by_cases hfm : f ∈ M
    · exact hmi e hem f hfm hne ha
    · exact (hrankR' f (Finset.mem_sdiff.mpr ⟨hf, hfm⟩)).2
        (hEq.symm.trans (hrankM e hem))
    · exact (hrankR' e (Finset.mem_sdiff.mpr ⟨he, hem⟩)).2
        (hEq.trans (hrankM f hfm))
    · have her : e ∈ R := Finset.mem_sdiff.mpr ⟨he, hem⟩
      have hfr : f ∈ R := Finset.mem_sdiff.mpr ⟨hf, hfm⟩
      rw [hrankR e her, hrankR f hfr] at hEq
      have hcEq : c ⟨e, her⟩ = c ⟨f, hfr⟩ := Fin.ext (by omega)
      have hne' : (⟨e, her⟩ : R) ≠ ⟨f, hfr⟩ := fun h => hne (congrArg Subtype.val h)
      rcases ha with h | h
      · exact hcL ⟨e, her⟩ ⟨f, hfr⟩ hne' h hcEq
      · exact hcR ⟨e, her⟩ ⟨f, hfr⟩ hne' h hcEq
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
  let P := (Finset.range d).erase (rank e)
  have hPc : P.card = d - 1 := by
    change ((Finset.range d).erase (rank e)).card = d - 1
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (hrank e he)), Finset.card_range]
  have hsub : O.image rank ⊆ P := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hfE, hfD⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (hrank f hfE)⟩
    rcases hfD with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hIc := Finset.card_image_of_injOn hi
  by_cases hshort' : (lists e).card < d
  · obtain ⟨hleft, hright⟩ := hshort e he hshort'
    have hna : e.1 ∉ A := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hnd : e.2 ∉ D := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hnem : e ∉ M := by
      intro h
      have hs := hside e h
      cases low
      · exact hnd hs
      · exact hna hs
    have henz := (hrankR' e (Finset.mem_sdiff.mpr ⟨he, hnem⟩)).2
    have hzP : z ∈ P := Finset.mem_erase.mpr ⟨henz.symm, Finset.mem_range.mpr hz⟩
    have hsub' : O.image rank ⊆ P.erase z := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, hsub ha⟩
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hfE, hfD⟩ := Finset.mem_filter.mp hf
      by_cases hfm : f ∈ M
      · have hs := hside f hfm
        have hr := hrankM f hfm
        cases low
        · change f.2 ∈ D at hs
          change rank f = d - 1 at hr
          rcases hfD with ⟨_, h⟩ | ⟨h, _⟩
          · have h' := hrank e he
            omega
          · exact (hnd (h.symm ▸ hs)).elim
        · change f.1 ∈ A at hs
          change rank f = 0 at hr
          rcases hfD with ⟨h, _⟩ | ⟨_, h⟩
          · exact (hna (h.symm ▸ hs)).elim
          · omega
      · exact (hrankR' f (Finset.mem_sdiff.mpr ⟨hfE, hfm⟩)).2
    have hh := Finset.card_le_card hsub'
    rw [Finset.card_erase_of_mem hzP, hPc, hIc] at hh
    have hb := hl e he
    change O.card < (lists e).card
    omega
  · have hh := Finset.card_le_card hsub
    rw [hPc, hIc] at hh
    change O.card < (lists e).card
    omega

private theorem pairs_except {α : Type*} [DecidableEq α]
    (U : Finset α) (z : α) (hz : z ∈ U) :
    ∃ P : Finset (Finset α), (∀ a ∈ P, a ⊆ U ∧ a.card = 2) ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b) ∧
      ∀ y ∈ U, y ≠ z → ∃ a ∈ P, y ∈ a := by
  classical
  have hpos := Finset.card_pos.mpr ⟨z, hz⟩
  let last : Fin U.card := ⟨U.card - 1, by omega⟩
  let eqv : Fin U.card ≃ U :=
    (Equiv.swap last (U.equivFin ⟨z, hz⟩)).trans U.equivFin.symm
  have hez : (eqv last).1 = z := by simp [eqv]
  let ix (i : Fin (U.card / 2)) (t : Fin 2) : Fin U.card :=
    ⟨2 * i.val + t.val, by have := i.isLt; have := t.isLt; omega⟩
  let v (i : Fin (U.card / 2)) (t : Fin 2) : α := (eqv (ix i t)).1
  have hv : ∀ i j s t, v i s = v j t → i = j ∧ s = t := by
    intro i j s t h
    have h' := congrArg Fin.val (eqv.injective (Subtype.ext h))
    change 2 * i.val + s.val = 2 * j.val + t.val at h'
    have hs := s.isLt
    have ht := t.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  let pair (i : Fin (U.card / 2)) : Finset α := {v i 0, v i 1}
  let P := Finset.univ.image pair
  have hpv : ∀ i t, v i t ∈ pair i := by
    intro i t
    have ht : t = 0 ∨ t = 1 := by
      have h := t.isLt
      by_cases h0 : t.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by show t.val = 1; omega))
    rcases ht with rfl | rfl <;> simp [pair]
  have hvp : ∀ i {w}, w ∈ pair i → ∃ t : Fin 2, v i t = w := by
    intro i w hw
    change w ∈ ({v i 0, v i 1} : Finset α) at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨?_, Finset.card_pair (fun h => ?_)⟩
    · intro w hw
      obtain ⟨t, rfl⟩ := hvp i hw
      exact (eqv (ix i t)).2
    · have hh := (hv i i 0 1 h).2
      have hn : (0 : Fin 2) ≠ 1 := by decide
      exact hn hh
  · intro a ha b hb hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.disjoint_left.mpr fun w hwi hwj => ?_
    obtain ⟨s, hs⟩ := hvp i hwi
    obtain ⟨t, ht⟩ := hvp j hwj
    exact hn (congrArg pair (hv i j s t (hs.trans ht.symm)).1)
  · intro y hy hyz
    let j := eqv.symm ⟨y, hy⟩
    have hey : (eqv j).1 = y := by simp [j]
    have hj := j.isLt
    have hj' : j.val ≠ U.card - 1 := by
      intro h
      have hEq : j = last := Fin.ext h
      exact hyz (hey.symm.trans (hEq ▸ hez))
    let i : Fin (U.card / 2) := ⟨j.val / 2, by omega⟩
    let t : Fin 2 := ⟨j.val % 2, by omega⟩
    have hij : ix i t = j := Fin.ext (by change 2 * (j.val / 2) + j.val % 2 = j.val; omega)
    have h : v i t = y := by simpa only [v, hij] using hey
    exact ⟨pair i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h ▸ hpv i t⟩

set_option maxHeartbeats 2000000 in
private theorem extend_simple_incidence {n : ℕ} (L : Finset (Finset (Fin n)))
    (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hbig : n ≤ 2 * B.card) (hseven : 7 ≤ n - B.card)
    (hinc : ∀ x ∈ B, (((L.erase B).filter
      (fun a => 2 ≤ (a ∩ (Finset.univ \ B)).card)).filter (fun a => x ∈ a)).card ≤ 1)
    (hcross : ∃ a ∈ (L.erase B).filter
      (fun a => 2 ≤ (a ∩ (Finset.univ \ B)).card), (a ∩ B).Nonempty) :
    ∃ c : L → Fin n, ∀ a b : L, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b := by
  classical
  let U : Finset (Fin n) := Finset.univ \ B
  let F := (L.erase B).filter (fun a => 2 ≤ (a ∩ U).card)
  have hsum : U.card + B.card = n := by
    simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  have hu : 7 ≤ U.card := by omega
  have hub : U.card ≤ B.card := by omega
  have hn : 0 < n := by omega
  have hU : ∀ {y}, y ∈ U ↔ y ∉ B := by intro y; simp [U]
  have hxy : ∀ {x y}, x ∈ B → y ∈ U → x ≠ y :=
    fun hx hy h => hU.mp hy (h ▸ hx)
  have hF : ∀ {a}, a ∈ F ↔ (a ≠ B ∧ a ∈ L) ∧ 2 ≤ (a ∩ U).card := by
    intro a
    simp [F]
  have unique : ∀ {a b : Finset (Fin n)} {x y : Fin n},
      a ∈ L → b ∈ L → x ≠ y → x ∈ a → y ∈ a → x ∈ b → y ∈ b → a = b := by
    intro a b x y ha hb hne hxa hya hxb hyb
    by_contra hab
    have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ b :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨hxa, hxb⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hya, hyb⟩))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have hh := hlin a ha b hb hab
    omega
  let T (y : Fin n) := F.filter (fun a => y ∈ a)
  let part (y : Fin n) (a : Finset (Fin n)) := (a ∩ U).erase y
  have hpartpos : ∀ y ∈ U, ∀ a ∈ T y, 1 ≤ (part y a).card := by
    intro y hy a ha
    obtain ⟨haF, hya⟩ := Finset.mem_filter.mp ha
    have h := (hF.mp haF).2
    change 1 ≤ ((a ∩ U).erase y).card
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hy⟩)]
    omega
  have hweight : ∀ y ∈ U, (∑ a ∈ T y, (part y a).card) ≤ U.card - 1 := by
    intro y hy
    have hd : (T y : Set (Finset (Fin n))).PairwiseDisjoint (part y) := by
      intro a ha b hb hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      obtain ⟨haz, hza⟩ := Finset.mem_erase.mp hz₁
      have hzb := (Finset.mem_erase.mp hz₂).2
      obtain ⟨haF, hya⟩ := Finset.mem_filter.mp (show a ∈ T y from ha)
      obtain ⟨hbF, hyb⟩ := Finset.mem_filter.mp (show b ∈ T y from hb)
      exact hne (unique (hF.mp haF).1.2 (hF.mp hbF).1.2 haz
        (Finset.mem_inter.mp hza).1 hya (Finset.mem_inter.mp hzb).1 hyb)
    rw [← Finset.card_biUnion hd, ← Finset.card_erase_of_mem hy]
    apply Finset.card_le_card
    exact Finset.biUnion_subset.mpr (fun a _ z hz => Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hz).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hz).2).2⟩)
  have hdeg : ∀ y ∈ U, (T y).card ≤ U.card - 1 := by
    intro y hy
    calc
      (T y).card = ∑ _a ∈ T y, 1 := by simp
      _ ≤ ∑ a ∈ T y, (part y a).card := Finset.sum_le_sum (hpartpos y hy)
      _ ≤ U.card - 1 := hweight y hy
  have hmax : ∀ y ∈ U, (T y).card = U.card - 1 →
      ∀ a ∈ T y, (part y a).card ≤ 1 := by
    intro y hy ht a ha
    have hrest : ((T y).erase a).card ≤ ∑ b ∈ (T y).erase a, (part y b).card := by
      calc
        ((T y).erase a).card = ∑ _b ∈ (T y).erase a, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun b hb => hpartpos y hy b (Finset.mem_erase.mp hb).2
    have h₁ := Finset.add_sum_erase (T y) (fun b => (part y b).card) ha
    have h₂ := Finset.card_erase_add_one ha
    have h₃ := hweight y hy
    omega
  let C := U.filter (fun y => ∀ z ∈ U, z ≠ y → ({y, z} : Finset (Fin n)) ∈ L)
  have hC : ∀ y ∈ U, (T y).card = U.card - 1 →
      (∀ a ∈ T y, ¬ (a ∩ B).Nonempty) → y ∈ C := by
    intro y hy hdeg' hdisj
    refine Finset.mem_filter.mpr ⟨hy, fun z hz hzy => ?_⟩
    obtain ⟨a, ha, hya, hza⟩ := hcov y z hzy.symm
    have hab : a ≠ B := fun h => hU.mp hy (h ▸ hya)
    have hsub : ({y, z} : Finset (Fin n)) ⊆ a ∩ U :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨hya, hy⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hza, hz⟩))
    have htwo := Finset.card_le_card hsub
    rw [Finset.card_pair hzy.symm] at htwo
    have haT : a ∈ T y :=
      Finset.mem_filter.mpr ⟨hF.mpr ⟨⟨hab, ha⟩, htwo⟩, hya⟩
    have hall : a ∩ U = a := Finset.inter_eq_left.mpr (fun w hw =>
      hU.mpr (fun hwb => hdisj a haT ⟨w, Finset.mem_inter.mpr ⟨hw, hwb⟩⟩))
    have hca := hmax y hy hdeg' a haT
    change ((a ∩ U).erase y).card ≤ 1 at hca
    rw [hall, Finset.card_erase_of_mem hya] at hca
    have heq : ({y, z} : Finset (Fin n)) = a := Finset.eq_of_subset_of_card_le
      (hsub.trans Finset.inter_subset_left) (by rw [Finset.card_pair hzy.symm]; omega)
    exact heq.symm ▸ ha
  have hnotC : ∃ z ∈ U, z ∉ C := by
    obtain ⟨a, ha, x, hx⟩ := hcross
    have haF : a ∈ F := ha
    obtain ⟨hxa, hxB⟩ := Finset.mem_inter.mp hx
    have htwo := (hF.mp haF).2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (a ∩ U).card by omega)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((a ∩ U).erase y).card by
      rw [Finset.card_erase_of_mem hy]; omega)
    obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
    obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz'
    refine ⟨y, hyU, fun hyC => ?_⟩
    have hp := (Finset.mem_filter.mp hyC).2 z hzU hzy
    have haeq := unique (hF.mp haF).1.2 hp hzy.symm hya hza
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hh : x ∈ ({y, z} : Finset (Fin n)) := haeq ▸ hxa
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    exact hh.elim (hxy hxB hyU) (hxy hxB hzU)
  obtain ⟨z, hz, hzC⟩ := hnotC
  obtain ⟨P, hP, hPd, hPc⟩ := pairs_except U z hz
  let M := P.filter (fun a => (a ∩ C).Nonempty)
  have hMP : M ⊆ P := Finset.filter_subset _ _
  have hMd : ∀ a ∈ M, Disjoint a B :=
    fun a ha => Finset.disjoint_left.mpr fun y hya hyB => hU.mp ((hP a (hMP ha)).1 hya) hyB
  have hMM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b :=
    fun a ha b hb => hPd a (hMP ha) b (hMP hb)
  have hMc : ∀ y ∈ C, ∃ a ∈ M, y ∈ a := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := hPc y (Finset.mem_filter.mp hy).1 (fun h => hzC (h ▸ hy))
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ⟨y, Finset.mem_inter.mpr ⟨hya, hy⟩⟩⟩, hya⟩
  have hMF : M ⊆ F := by
    intro a ha
    obtain ⟨haU, hcard⟩ := hP a (hMP ha)
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hya, hyC⟩ := Finset.mem_inter.mp hy
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (a.erase y).card by
      rw [Finset.card_erase_of_mem hya, hcard]; decide)
    obtain ⟨hwy, hwa⟩ := Finset.mem_erase.mp hw
    have hp := (Finset.mem_filter.mp hyC).2 w (haU hwa) hwy
    have heq : ({y, w} : Finset (Fin n)) = a := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hya (Finset.singleton_subset_iff.mpr hwa))
      (by rw [Finset.card_pair hwy.symm, hcard])
    exact hF.mpr ⟨⟨fun h => hU.mp (haU hya) (h ▸ hya), heq ▸ hp⟩,
      by rw [Finset.inter_eq_left.mpr haU, hcard]⟩
  let pair (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}
  let G := (B ×ˢ U).filter (fun e => pair e ∈ L)
  have hG : ∀ {e}, e ∈ G ↔ e.1 ∈ B ∧ e.2 ∈ U ∧ pair e ∈ L := by
    intro e
    simp [G, and_assoc]
  have hGsub : G ⊆ B ×ˢ U := Finset.filter_subset _ _
  have hpairB : ∀ e ∈ G, pair e ≠ B := by
    intro e he h
    exact hU.mp (hG.mp he).2.1
      (h ▸ (show e.2 ∈ pair e from Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hpairF : ∀ x ∈ B, ∀ y ∈ U, pair (x, y) ∉ F := by
    intro x hx y hy h
    have hh := (hF.mp h).2
    have sub : pair (x, y) ∩ U ⊆ {y} := by
      intro w hw
      obtain ⟨hw, hwU⟩ := Finset.mem_inter.mp hw
      change w ∈ ({x, y} : Finset (Fin n)) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      exact Finset.mem_singleton.mpr (hw.resolve_left (fun he => hU.mp hwU (he.symm ▸ hx)))
    have := Finset.card_le_card sub
    simp only [Finset.card_singleton] at this
    omega
  have hnedge : ∀ x ∈ B, ∀ y ∈ U, ∀ a ∈ F, x ∈ a → y ∈ a → (x, y) ∉ G := by
    intro x hx y hy a ha hxa hya hg
    have h := unique (hF.mp ha).1.2 (hG.mp hg).2.2 (hxy hx hy)
      hxa hya (show x ∈ pair (x, y) from Finset.mem_insert_self _ _)
      (show y ∈ pair (x, y) from Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hpairF x hx y hy (h ▸ ha)
  have hpairInj : ∀ e ∈ G, ∀ f ∈ G, pair e = pair f → e = f := by
    intro e he f hf h
    have he' := hG.mp he
    have hf' := hG.mp hf
    have h₁ : e.1 ∈ pair f := h ▸ Finset.mem_insert_self _ _
    have h₂ : e.2 ∈ pair f := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2.1))
      (h₂.resolve_left (hxy hf'.1 he'.2.1).symm)
  have hclass : ∀ a ∈ L, a ≠ B → a ∉ F → ∃ e ∈ G, a = pair e := by
    intro a ha hab haF
    have hcB := hlin a ha B hB hab
    have hcU : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact haF (hF.mpr ⟨⟨hab, ha⟩, by omega⟩)
    have heq : (a ∩ B) ∪ (a ∩ U) = a := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, hU]
      tauto
    have hd : Disjoint (a ∩ B) (a ∩ U) := Finset.disjoint_left.mpr fun w h₁ h₂ =>
      hU.mp (Finset.mem_inter.mp h₂).2 (Finset.mem_inter.mp h₁).2
    have hc := Finset.card_union_of_disjoint hd
    rw [heq] at hc
    have hs := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (a ∩ B).card = 1 by omega)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (a ∩ U).card = 1 by omega)
    have hxB := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hyU := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hPair : a = pair (x, y) := by
      rw [← heq, hx, hy]
      ext w
      simp [pair]
    exact ⟨(x, y), hG.mpr ⟨hxB, hyU, hPair ▸ ha⟩, hPair⟩
  let q := (3 * U.card - 3) / 2
  obtain ⟨cU, hcU⟩ := E19ChangLawler.color_LU_chang_lawler
    (db := 0) (q := q) L B hB hlin hinc (by change 2 ≤ U.card; omega)
    (by change 3 * ((U.card - 3) / 2) + min 0 ((U.card - 3) / 3) + 1 ≤ q
        simp only [zero_min]; dsimp only [q]; omega)
    (by change 3 * U.card - 5 + 3 * min 0 ((U.card - 2) / 2) < 2 * q
        simp only [zero_min, mul_zero, add_zero]; dsimp only [q]; omega)
  have hq : q ≤ n - 1 := by dsimp only [q]; omega
  let zero' : Fin (n - 1) := ⟨0, by omega⟩
  let d (a : Finset (Fin n)) : Fin (n - 1) :=
    if h : a ∈ F then ⟨(cU ⟨a, h⟩).val, (cU ⟨a, h⟩).isLt.trans_le hq⟩ else zero'
  have hd : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
    intro a ha b hb hne hmeet heq
    unfold d at heq
    rw [dif_pos ha, dif_pos hb] at heq
    have hv : (cU ⟨a, ha⟩).val = (cU ⟨b, hb⟩).val :=
      congrArg (fun t : Fin (n - 1) => t.val) heq
    exact hcU ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (congrArg Subtype.val h)) hmeet (Fin.ext hv)
  let R (x : Fin n) := (F \ M).filter (fun a => x ∈ a)
  let used (e : Fin n × Fin n) := (R e.1).image d ∪ (R e.2).image d
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) := Finset.univ \ used e
  have hrT : ∀ x, R x ⊆ T x := fun x =>
    Finset.filter_subset_filter _ (Finset.sdiff_subset : F \ M ⊆ F)
  have hcounts : ∀ e ∈ G, (R e.1).card ≤ 1 ∧ (R e.2).card ≤ U.card - 1 ∧
      n - 1 ≤ (lists e).card + (R e.1).card + (R e.2).card := by
    intro e he
    obtain ⟨hx, hy, _⟩ := hG.mp he
    have hl := (Finset.card_le_card (hrT e.1)).trans (hinc e.1 hx)
    have hr := (Finset.card_le_card (hrT e.2)).trans (hdeg e.2 hy)
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used e))
    rw [Finset.card_univ, Fintype.card_fin] at hh
    change (lists e).card + (used e).card = n - 1 at hh
    have hused : (used e).card ≤ (R e.1).card + (R e.2).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact ⟨hl, hr, by omega⟩
  have hshort : ∀ e ∈ G, (lists e).card < B.card →
      (row G e.1).card < B.card ∧ (col G e.2).card < B.card := by
    intro e he hlt
    obtain ⟨hxB, hyU, _⟩ := hG.mp he
    obtain ⟨hx, hy, htotal⟩ := hcounts e he
    have hxpos : 0 < (R e.1).card := by omega
    have hyeq : (R e.2).card = U.card - 1 := by omega
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp hxpos
      obtain ⟨haF, hxa⟩ := Finset.mem_filter.mp ha
      have ha' := (Finset.mem_sdiff.mp haF).1
      have ht := (hF.mp ha').2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (a ∩ U).card by omega)
      obtain ⟨hya, hyU'⟩ := Finset.mem_inter.mp hy
      have hnG := hnedge e.1 hxB y hyU' a ha' hxa hya
      have hbound := row_bound hGsub e.1
      have hne : (row G e.1).card ≠ U.card := fun h => hnG (hbound.2 h y hyU')
      have := hbound.1
      omega
    · by_cases hmeet : ∃ a ∈ T e.2, (a ∩ B).Nonempty
      · obtain ⟨a, ha, x, hx⟩ := hmeet
        obtain ⟨hxa, hxB'⟩ := Finset.mem_inter.mp hx
        obtain ⟨haF, hya⟩ := Finset.mem_filter.mp ha
        have hnG := hnedge x hxB' e.2 hyU a haF hxa hya
        have hb := col_bound hGsub e.2
        have hne : (col G e.2).card ≠ B.card := fun h => hnG (hb.2 h x hxB')
        exact lt_of_le_of_ne hb.1 hne
      · have ht : (T e.2).card = U.card - 1 := by
          have hh := Finset.card_le_card (hrT e.2)
          have hh' := hdeg e.2 hyU
          omega
        have hyC := hC e.2 hyU ht (fun a ha h => hmeet ⟨a, ha, h⟩)
        obtain ⟨a, haM, hya⟩ := hMc e.2 hyC
        have haT : a ∈ T e.2 := Finset.mem_filter.mpr ⟨hMF haM, hya⟩
        have hsub : R e.2 ⊆ (T e.2).erase a := by
          intro b hb
          refine Finset.mem_erase.mpr ⟨?_, hrT e.2 hb⟩
          rintro rfl
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2 haM
        have hh := Finset.card_le_card hsub
        have hdec := Finset.card_erase_add_one haT
        omega
  obtain ⟨cG, hcGlist, hcG⟩ := color_grid B U G hGsub hub (by omega) zero' lists
    (fun e he => by obtain ⟨_, _, h⟩ := hcounts e he
                    have h' := hcounts e he
                    omega) hshort
  let zero : Fin n := ⟨0, hn⟩
  let lift (a : Fin (n - 1)) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  have hLift : Function.Injective lift := by
    intro a b h
    have hv := congrArg Fin.val h
    change a.val + 1 = b.val + 1 at hv
    exact Fin.ext (by omega)
  have hLiftZero : ∀ a, lift a ≠ zero := by
    intro a h
    have hv := congrArg Fin.val h
    change a.val + 1 = 0 at hv
    omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a = B ∨ a ∈ M then zero
    else if a ∈ F then lift (d a)
    else if h : ∃ e ∈ G, a = pair e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a, a = B ∨ a ∈ M → color a = zero :=
    fun a h => by simp [color, h]
  have hcolorF : ∀ a ∈ F \ M, color a = lift (d a) := by
    intro a ha
    obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp ha
    simp [color, (hF.mp haF).1.1, haM, haF]
  have hcolorG : ∀ e ∈ G, color (pair e) = lift (cG e) := by
    intro e he
    have he' := hG.mp he
    have hnF := hpairF e.1 he'.1 e.2 he'.2.1
    have hn0 : ¬ (pair e = B ∨ pair e ∈ M) :=
      fun h => h.elim (hpairB e he) (fun h => hnF (hMF h))
    have hex : ∃ f ∈ G, pair e = pair f := ⟨e, he, rfl⟩
    have hh := hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0, if_neg hnF, dif_pos hex, ← hh]
  have hkind : ∀ a ∈ L, (a = B ∨ a ∈ M) ∨ a ∈ F \ M ∨ ∃ e ∈ G, a = pair e := by
    intro a ha
    by_cases h : a = B ∨ a ∈ M
    · exact Or.inl h
    · by_cases hf : a ∈ F
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hf, fun hm => h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb => h (Or.inl hb)) hf))
  have hmix : ∀ a ∈ F \ M, ∀ e ∈ G, (a ∩ pair e).Nonempty → color a ≠ color (pair e) := by
    intro a ha e he hmeet h
    rw [hcolorF a ha, hcolorG e he] at h
    have hh := hLift h
    obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxa, hxe⟩ := Finset.mem_inter.mp hx
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxe
    have hu' : d a ∈ used e := by
      rcases hxe with hxe | hxe
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨ha, hxe ▸ hxa⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨ha, hxe ▸ hxa⟩, rfl⟩)
    exact (Finset.mem_sdiff.mp (hcGlist e he)).2 (hh ▸ hu')
  refine ⟨fun a => color a.1, ?_⟩
  intro a b hab hmeet hcol
  have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  change color a.1 = color b.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e, he, hae⟩ <;>
    rcases hkind b.1 b.2 with hb | hb | ⟨f, hf, hbf⟩
  · have hdisj : Disjoint a.1 b.1 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hne (ha.trans hb.symm)).elim
      · exact ha.symm ▸ (hMd b.1 hb).symm
      · exact hb.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha b.1 hb hne
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha, hcolorF _ hb] at hcol
    exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha, hbf, hcolorG _ hf] at hcol
    exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha, hcolor0 _ hb] at hcol
    exact hLiftZero _ hcol
  · rw [hcolorF _ ha, hcolorF _ hb] at hcol
    exact hd _ (Finset.mem_sdiff.mp ha).1 _ (Finset.mem_sdiff.mp hb).1 hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hbf ▸ hmeet) (hbf ▸ hcol)
  · rw [hae, hcolorG _ he, hcolor0 _ hb] at hcol
    exact hLiftZero _ hcol
  · exact hmix _ hb e he (by rw [Finset.inter_comm, ← hae]; exact hmeet)
      (by rw [← hae]; exact hcol.symm)
  · rw [hae, hbf, hcolorG _ he, hcolorG _ hf] at hcol
    have hpne : e ≠ f := fun h => hne (hae.trans ((congrArg pair h).trans hbf.symm))
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    rw [hae] at hw₁
    rw [hbf] at hw₂
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have h₁ := hG.mp he
    have h₂ := hG.mp hf
    have hadj : adjacent e f := by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2.1 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2.1 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)

theorem solve : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2.H1 := by
  intro n L _ hsize hlin hcov _ hnear hw
  obtain ⟨B, hB, hbig, hinc, hcross, _, _, _, _⟩ := hw
  have hseven : 7 ≤ n - B.card := by
    have h := fun h => hnear ⟨B, hB, h⟩
    omega
  exact extend_simple_incidence L B hB hsize hlin hcov hbig hseven hinc hcross

end E19SimpleIncidence

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2.H1 :=
  E19SimpleIncidence.solve
