import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

/-! Pair-cycle and degree bounds for the degree-seven case. -/

namespace E19HighPairs
open Finset

private lemma avoid_one {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : 2 ≤ A.card) (a : α) : ∃ b ∈ A, b ≠ a := by
  have h : 0 < (A.erase a).card := by
    by_cases ha : a ∈ A
    · rw [card_erase_of_mem ha]; omega
    · rw [erase_eq_of_notMem ha]; omega
  obtain ⟨b, hb⟩ := card_pos.mp h
  exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩

private lemma four_lists_from_diff {α : Type*} [DecidableEq α]
    (A B C D : Finset α) (hB : 2 ≤ B.card) (hC : 2 ≤ C.card) (hD : 2 ≤ D.card)
    {a : α} (ha : a ∈ A) (had : a ∉ D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D,
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  obtain ⟨b, hb, hba⟩ := avoid_one B hB a
  obtain ⟨c, hc, hcb⟩ := avoid_one C hC b
  obtain ⟨d, hd, hdc⟩ := avoid_one D hD c
  exact ⟨a, ha, b, hb, c, hc, d, hd, hba.symm, hcb.symm, hdc.symm, fun h => had (h ▸ hd)⟩

lemma four_lists {α : Type*} [DecidableEq α]
    (A B C D : Finset α) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hC : 2 ≤ C.card) (hD : 2 ≤ D.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D,
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  classical
  obtain ⟨A', hAs, hAc⟩ := exists_subset_card_eq hA
  obtain ⟨B', hBs, hBc⟩ := exists_subset_card_eq hB
  obtain ⟨C', hCs, hCc⟩ := exists_subset_card_eq hC
  obtain ⟨D', hDs, hDc⟩ := exists_subset_card_eq hD
  suffices h : ∃ a ∈ A', ∃ b ∈ B', ∃ c ∈ C', ∃ d ∈ D',
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := h
    exact ⟨a, hAs ha, b, hBs hb, c, hCs hc, d, hDs hd, h⟩
  have diff (X Y : Finset α) (hX : X.card = 2) (hY : Y.card = 2) (h : X ≠ Y) :
      ∃ x ∈ X, x ∉ Y := by
    by_contra! hn
    exact h (eq_of_subset_of_card_le hn (by omega))
  by_cases hAD : A' = D'
  · by_cases hBA : B' = A'
    · by_cases hCB : C' = B'
      · obtain ⟨a, b, hab, h⟩ := card_eq_two.mp hAc
        rw [hCB, hBA, ← hAD, h]
        exact ⟨a, by simp, b, by simp, a, by simp, b, by simp, hab, hab.symm, hab, hab.symm⟩
      · obtain ⟨c, hc, hn⟩ := diff C' B' hCc hBc hCB
        obtain ⟨c, hc, d, hd, a, ha, b, hb, hcd, hda, hab, hbc⟩ :=
          four_lists_from_diff C' D' A' B' hDc.ge hAc.ge hBc.ge hc hn
        exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, hda⟩
    · obtain ⟨b, hb, hn⟩ := diff B' A' hBc hAc hBA
      obtain ⟨b, hb, c, hc, d, hd, a, ha, hbc, hcd, hda, hab⟩ :=
        four_lists_from_diff B' C' D' A' hCc.ge hDc.ge hAc.ge hb hn
      exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, hda⟩
  · obtain ⟨a, ha, hn⟩ := diff A' D' hAc hDc hAD
    exact four_lists_from_diff A' B' C' D' hBc.ge hCc.ge hDc.ge ha hn

private abbrev Block := Finset (Fin 12)
private abbrev Family := Finset Block
private abbrev Colouring (S : Family) (f : Block → Fin 12) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → f a ≠ f b

lemma cycle_extension (S : Family) (e₀ e₁ e₂ e₃ : Block) (f : Block → Fin 12)
    (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₀₃ : e₀ ≠ e₃)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hd₀₂ : Disjoint e₀ e₂) (hd₁₃ : Disjoint e₁ e₃)
    (hcol : Colouring (S \ {e₀, e₁, e₂, e₃}) f)
    (hbound : ∀ e ∈ ({e₀, e₁, e₂, e₃} : Family),
      ((S \ {e₀, e₁, e₂, e₃}).filter fun a => (e ∩ a).Nonempty).card ≤ 10) :
    ∃ g, Colouring S g := by
  classical
  let T : Family := {e₀, e₁, e₂, e₃}
  let F := S \ T
  let A (e : Block) : Finset (Fin 12) := univ \ ((F.filter fun a => (e ∩ a).Nonempty).image f)
  have ha (e : Block) (he : e ∈ T) : 2 ≤ (A e).card := by
    have hsize := (card_image_le (s := F.filter fun a => (e ∩ a).Nonempty) (f := f)).trans
      (hbound e he)
    dsimp only [A]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, c₃, hc₃, hc₀₁, hc₁₂, hc₂₃, hc₃₀⟩ :=
    four_lists (A e₀) (A e₁) (A e₂) (A e₃)
      (ha _ (by simp [T])) (ha _ (by simp [T])) (ha _ (by simp [T])) (ha _ (by simp [T]))
  let g (e : Block) : Fin 12 :=
    if e = e₀ then c₀ else if e = e₁ then c₁ else if e = e₂ then c₂ else if e = e₃ then c₃ else f e
  have hg₀ : g e₀ = c₀ := by simp [g]
  have hg₁ : g e₁ = c₁ := by simp [g, h₀₁.symm]
  have hg₂ : g e₂ = c₂ := by simp [g, h₀₂.symm, h₁₂.symm]
  have hg₃ : g e₃ = c₃ := by simp [g, h₀₃.symm, h₁₃.symm, h₂₃.symm]
  have hg (a : Block) (ha : a ∉ T) : g a = f a := by
    simp only [T, mem_insert, mem_singleton, not_or] at ha
    simp [g, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
  have good (a : Block) (ha : a ∈ T) : g a ∈ A a := by
    simp only [T, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simpa only [hg₀] using hc₀
    · simpa only [hg₁] using hc₁
    · simpa only [hg₂] using hc₂
    · simpa only [hg₃] using hc₃
  have cross (a b : Block) (ha : a ∈ T) (hb : b ∈ F) (hab : (a ∩ b).Nonempty) :
      g a ≠ g b := by
    intro h
    have hn := (mem_sdiff.mp (good a ha)).2
    rw [h, hg b (mem_sdiff.mp hb).2] at hn
    exact hn (mem_image_of_mem _ (mem_filter.mpr ⟨hb, hab⟩))
  have clash {a b : Block} (h : Disjoint a b) (hm : (a ∩ b).Nonempty) : False := by
    obtain ⟨v, hv⟩ := hm
    exact (disjoint_left.mp h) (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have within (a b : Block) (ha : a ∈ T) (hb : b ∈ T) (hn : a ≠ b) (hab : (a ∩ b).Nonempty) :
      g a ≠ g b := by
    simp only [T, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hn rfl).elim
      | exact (clash hd₀₂ hab).elim
      | exact (clash hd₀₂.symm hab).elim
      | exact (clash hd₁₃ hab).elim
      | exact (clash hd₁₃.symm hab).elim
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₀₁
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₁₂
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₂₃
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₃₀
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₀₁.symm
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₁₂.symm
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₂₃.symm
      | simpa only [hg₀, hg₁, hg₂, hg₃] using hc₃₀.symm
  refine ⟨g, fun a ha b hb hn hab => ?_⟩
  by_cases ha' : a ∈ T <;> by_cases hb' : b ∈ T
  · exact within a b ha' hb' hn hab
  · exact cross a b ha' (mem_sdiff.mpr ⟨hb, hb'⟩) hab
  · exact (cross b a hb' (mem_sdiff.mpr ⟨ha, ha'⟩) (by rwa [inter_comm])).symm
  · rw [hg a ha', hg b hb']
    exact hcol a (mem_sdiff.mpr ⟨ha, ha'⟩) b (mem_sdiff.mpr ⟨hb, hb'⟩) hn hab


private def degree (S : Family) (x : Fin 12) : ℕ := (S.filter fun e => x ∈ e).card

private lemma pair_conflict_card (S : Family)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {x y : Fin 12} (hxy : x ≠ y) (he : ({x, y} : Block) ∈ S) :
    (((S.erase {x,y}).filter fun a => (({x,y} : Block) ∩ a).Nonempty).card) + 2 =
      degree S x + degree S y := by
  let X := (S.erase {x,y}).filter fun a => x ∈ a
  let Y := (S.erase {x,y}).filter fun a => y ∈ a
  have heq : (S.erase {x,y}).filter (fun a => (({x,y} : Block) ∩ a).Nonempty) = X ∪ Y := by
    ext a
    simp only [X, Y, mem_filter, mem_union, Finset.Nonempty, mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, z, hz, hza⟩
      rcases hz with rfl | rfl
      · exact Or.inl ⟨ha, hza⟩
      · exact Or.inr ⟨ha, hza⟩
    · rintro (⟨ha, hx⟩ | ⟨ha, hy⟩)
      · exact ⟨ha, x, Or.inl rfl, hx⟩
      · exact ⟨ha, y, Or.inr rfl, hy⟩
  have hd : Disjoint X Y := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    have hy := (mem_filter.mp hb).2
    have hh := hlin a (mem_erase.mp ha).2 _ he (mem_erase.mp ha).1
    have sub : ({x,y} : Block) ⊆ a ∩ {x,y} := by
      intro z hz
      refine mem_inter.mpr ⟨?_, hz⟩
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hh' := card_le_card sub
    rw [card_pair hxy] at hh'
    omega
  have hx : X = (S.filter fun a => x ∈ a).erase {x,y} := by
    ext a
    simp only [X, mem_filter, mem_erase]
    tauto
  have hy : Y = (S.filter fun a => y ∈ a).erase {x,y} := by
    ext a
    simp only [Y, mem_filter, mem_erase]
    tauto
  have hcX : X.card + 1 = degree S x := by
    rw [hx]
    exact card_erase_add_one (mem_filter.mpr ⟨he, by simp⟩)
  have hcY : Y.card + 1 = degree S y := by
    rw [hy]
    exact card_erase_add_one (mem_filter.mpr ⟨he, by simp⟩)
  rw [heq, card_union_of_disjoint hd]
  omega

private lemma outside_bound (S T : Family) (e a b : Block)
    (he : e ∈ T) (ha : a ∈ S) (hb : b ∈ S) (haT : a ∈ T) (hbT : b ∈ T)
    (hea : e ≠ a) (heb : e ≠ b) (hab : a ≠ b)
    (hea' : (e ∩ a).Nonempty) (heb' : (e ∩ b).Nonempty)
    (hdeg : ((S.erase e).filter fun c => (e ∩ c).Nonempty).card ≤ 12) :
    ((S \ T).filter fun c => (e ∩ c).Nonempty).card ≤ 10 := by
  let C := (S.erase e).filter fun c => (e ∩ c).Nonempty
  have haC : a ∈ C := mem_filter.mpr ⟨mem_erase.mpr ⟨hea.symm, ha⟩, hea'⟩
  have hbC : b ∈ C.erase a := mem_erase.mpr
    ⟨hab.symm, mem_filter.mpr ⟨mem_erase.mpr ⟨heb.symm, hb⟩, heb'⟩⟩
  have hsub : (S \ T).filter (fun c => (e ∩ c).Nonempty) ⊆ (C.erase a).erase b := by
    intro c hc
    obtain ⟨hc, hmeet⟩ := mem_filter.mp hc
    obtain ⟨hcS, hcT⟩ := mem_sdiff.mp hc
    refine mem_erase.mpr ⟨fun h => hcT (h.symm ▸ hbT), ?_⟩
    refine mem_erase.mpr ⟨fun h => hcT (h.symm ▸ haT), ?_⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hcT (h.symm ▸ he), hcS⟩, hmeet⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hbC, card_erase_of_mem haC] at hcard
  change C.card ≤ 12 at hdeg
  omega

theorem no_tight_four_cycle (S : Family)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hn : ¬ ∃ f, Colouring S f)
    (hmin : ∀ e ∈ S, ∃ f, Colouring (S.erase e) f)
    {x y z w : Fin 12} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h0 : ({x,y} : Block) ∈ S) (h1 : ({y,z} : Block) ∈ S)
    (h2 : ({z,w} : Block) ∈ S) (h3 : ({w,x} : Block) ∈ S)
    (hdeg0 : degree S x + degree S y = 14) (hdeg1 : degree S y + degree S z = 14)
    (hdeg2 : degree S z + degree S w = 14) (hdeg3 : degree S w + degree S x = 14) : False := by
  let a : Block := {x,y}
  let b : Block := {y,z}
  let c : Block := {z,w}
  let d : Block := {w,x}
  let T : Family := {a,b,c,d}
  obtain ⟨f, hf⟩ := hmin a h0
  have hcol : Colouring (S \ T) f := by
    have hs : S \ T ⊆ S.erase a := by
      intro k hk
      exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hk).2 (he.symm ▸ mem_insert_self _ _),
        (mem_sdiff.mp hk).1⟩
    intro u hu v hv hn hm
    exact hf u (hs hu) v (hs hv) hn hm
  have hneq {u v r s t : Fin 12} (hu : t = u ∨ t = v) (hr : t ≠ r) (hs : t ≠ s) :
      ({u,v} : Block) ≠ {r,s} := by
    intro h
    have ht : t ∈ ({u,v} : Block) := by simpa only [mem_insert, mem_singleton] using hu
    rw [h, mem_insert, mem_singleton] at ht
    exact ht.elim hr hs
  have hab : a ≠ b := hneq (Or.inl rfl) hxy hxz
  have hac : a ≠ c := hneq (Or.inl rfl) hxz hxw
  have had : a ≠ d := hneq (Or.inr rfl) hyw hxy.symm
  have hbc : b ≠ c := hneq (Or.inl rfl) hyz hyw
  have hbd : b ≠ d := hneq (Or.inl rfl) hyw hxy.symm
  have hcd : c ≠ d := hneq (Or.inl rfl) hzw hxz.symm
  have hac' : Disjoint a c := by
    simp only [a, c, disjoint_left, mem_insert, mem_singleton]
    rintro t (rfl | rfl)
    · exact fun h => h.elim hxz hxw
    · exact fun h => h.elim hyz hyw
  have hbd' : Disjoint b d := by
    simp only [b, d, disjoint_left, mem_insert, mem_singleton]
    rintro t (rfl | rfl)
    · exact fun h => h.elim hyw hxy.symm
    · exact fun h => h.elim hzw hxz.symm
  have hab' : (a ∩ b).Nonempty := ⟨y, by simp [a,b]⟩
  have hbc' : (b ∩ c).Nonempty := ⟨z, by simp [b,c]⟩
  have hcd' : (c ∩ d).Nonempty := ⟨w, by simp [c,d]⟩
  have hda' : (d ∩ a).Nonempty := ⟨x, by simp [d,a]⟩
  have hs (e : Block) (he : e ∈ T) :
      ((S.erase e).filter fun a => (e ∩ a).Nonempty).card ≤ 12 := by
    simp only [T, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · have hh := pair_conflict_card S hlin hxy h0
      change ((S.erase a).filter fun a' => (a ∩ a').Nonempty).card + 2 = _ at hh
      omega
    · have hh := pair_conflict_card S hlin hyz h1
      change ((S.erase b).filter fun a' => (b ∩ a').Nonempty).card + 2 = _ at hh
      omega
    · have hh := pair_conflict_card S hlin hzw h2
      change ((S.erase c).filter fun a' => (c ∩ a').Nonempty).card + 2 = _ at hh
      omega
    · have hh := pair_conflict_card S hlin hxw.symm h3
      change ((S.erase d).filter fun a' => (d ∩ a').Nonempty).card + 2 = _ at hh
      omega
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hcT : c ∈ T := by simp [T]
  have hdT : d ∈ T := by simp [T]
  refine hn (cycle_extension S a b c d f hab hac had hbc hbd hcd hac' hbd' hcol ?_)
  intro e he
  change e ∈ T at he
  have h := hs e he
  simp only [T, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact outside_bound S T a b d haT h1 h3 hbT hdT hab had hbd hab'
      (by simpa only [inter_comm] using hda') h
  · exact outside_bound S T b a c hbT h0 h2 haT hcT hab.symm hbc hac
      (by simpa only [inter_comm] using hab') hbc' h
  · exact outside_bound S T c b d hcT h1 h3 hbT hdT hbc.symm hcd hbd
      (by simpa only [inter_comm] using hbc') hcd' h
  · exact outside_bound S T d a c hdT h0 h2 haT hcT had.symm hcd.symm hac hda'
      (by simpa only [inter_comm] using hcd') h


open scoped Classical

private abbrev Big (S : Family) := S.filter fun a => 3 ≤ a.card
private abbrev Small (S : Family) := S.filter fun a => a.card = 2
private abbrev pairDegree (S : Family) (x : Fin 12) := degree (Small S) x
private abbrev largeDegree (S : Family) (x : Fin 12) := degree (Big S) x
private abbrev high (S : Family) : Block := univ.filter fun x => 8 ≤ degree S x
private abbrev volume (S : Family) := ∑ b ∈ S, b.card

private structure Frame (L : Family) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ x y : Fin 12, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e
  upper : ∀ a ∈ L, a.card ≤ 5
  pentad : ∃ a ∈ L, a.card = 5
  card_upper : L.card ≤ 35
  full : ((Big L).biUnion id).card = 12

private def MinCritical (L M S : Family) : Prop :=
  S ⊆ M ∧ M ⊆ L ∧ (¬ ∃ f, Colouring S f) ∧ (∀ e ∈ S, ∃ f, Colouring (S.erase e) f)

theorem minimal_core {L M : Family} (hm : M ⊆ L)
    (hnot : ¬ ∃ f, Colouring M f) : ∃ S, MinCritical L M S := by
  let candidates := M.powerset.filter fun S => ¬ ∃ f, Colouring S f
  obtain ⟨S, hS, hmin⟩ := exists_min_image candidates Finset.card
    ⟨M, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hnot⟩⟩
  obtain ⟨hsub, hn⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hsub
  refine ⟨S, hs, hm, hn, fun e he => ?_⟩
  by_contra he'
  have hc : S.erase e ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), he'⟩
  have hle := hmin _ hc
  have hcard := card_erase_add_one he
  omega

private lemma sum_degree (S : Family) (U : Block) :
    ∑ v ∈ U, degree S v = ∑ b ∈ S, (b ∩ U).card := by
  calc
    _ = ∑ v ∈ U, ∑ b ∈ S, (if v ∈ b then 1 else 0) :=
      sum_congr rfl fun v _ => card_filter _ _
    _ = ∑ b ∈ S, ∑ v ∈ U, (if v ∈ b then 1 else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter]
      congr 1
      ext v
      simp [and_comm]

private lemma degree_split {S : Family} (hsize : ∀ b ∈ S, 2 ≤ b.card) (v : Fin 12) :
    degree S v = pairDegree S v + largeDegree S v := by
  have heq : S.filter (fun b => v ∈ b) =
      ((Small S).filter fun b => v ∈ b) ∪ ((Big S).filter fun b => v ∈ b) := by
    ext b
    simp only [Small, Big, mem_filter, mem_union]
    constructor
    · rintro ⟨hb, hv⟩
      have hi := hsize _ hb
      by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
    · rintro (⟨⟨hb, _⟩, hv⟩ | ⟨⟨hb, _⟩, hv⟩) <;> exact ⟨hb, hv⟩
  have hd : Disjoint ((Small S).filter fun b => v ∈ b) ((Big S).filter fun b => v ∈ b) := by
    rw [disjoint_left]
    intro b hx hy
    have h₂ := (mem_filter.mp (mem_filter.mp hx).1).2
    have h₃ := (mem_filter.mp (mem_filter.mp hy).1).2
    omega
  exact congrArg card heq |>.trans (card_union_of_disjoint hd)

private lemma degree_budget {L S : Family} (h : Frame L) (hs : S ⊆ L) (v : Fin 12) :
    pairDegree S v + 2 * largeDegree S v ≤ 11 := by
  have hbud := E19H4Analytic.deg2_add_two_L3_le_11 L S hs h.size h.linear h.cover v
  have hsub : ((Big S).filter fun a => v ∈ a) ⊆ (L.filter fun a => 3 ≤ a.card ∧ v ∈ a) := by
    intro a ha
    simp only [Big, mem_filter] at ha
    exact mem_filter.mpr ⟨hs ha.1.1, ha.1.2, ha.2⟩
  have hc := card_le_card hsub
  have hp : pairDegree S v = (S.filter fun a => a.card = 2 ∧ v ∈ a).card := by
    simp [degree, Small, filter_filter]
  rw [hp]
  change ((Big S).filter fun a => v ∈ a).card ≤ _ at hc
  change _ + 2 * ((Big S).filter fun a => v ∈ a).card ≤ 11
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hc) _).trans hbud

private lemma degree_upper {L S : Family} (h : Frame L) (hs : S ⊆ L) (v : Fin 12) :
    degree S v ≤ 10 := by
  obtain ⟨b, hb, hv⟩ := E19H1H2Analytic.mem_support_of_full_support_12 L h.full v
  have hp : 0 < largeDegree L v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hv⟩⟩
  have hbud := degree_budget h (Subset.rfl : L ⊆ L) v
  have hsplit := degree_split h.size v
  have hle : degree S v ≤ degree L v := card_le_card (filter_subset_filter _ hs)
  omega

private lemma volume_upper {L S : Family} (h : Frame L) (hs : S ⊆ L) : volume S ≤ 84 := by
  have hel := E19H4Analytic.volume_identity_12 L h.size h.upper h.linear h.cover
  have hS : volume S ≤ volume L := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, hp5⟩ := h.pentad
  have h5 : 1 ≤ (L.filter fun a => a.card = 5).card :=
    card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hp5⟩⟩
  have hc := h.card_upper
  change 2 * volume L + (L.filter fun a => a.card = 4).card +
    3 * (L.filter fun a => a.card = 5).card = 3 * L.card + 66 at hel
  omega

private lemma high_incidence {L S : Family} (h : Frame L) (hs : S ⊆ L) (U : Block) :
    ∑ b ∈ S, (b ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  have hc := E19H4Analytic.sum_choose_two_inter L U h.linear h.cover
  rw [sum_filter] at hc
  have hh : ∑ b ∈ L, (b ∩ U).card.choose 2 =
      ∑ b ∈ L, if 2 ≤ (b ∩ U).card then (b ∩ U).card.choose 2 else 0 := by
    apply sum_congr rfl
    intro b hb
    split_ifs with h2
    · rfl
    · exact Nat.choose_eq_zero_of_lt (by omega)
  rw [← hh] at hc
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans_eq hc

private lemma full_min_degree {L : Family} (h : Frame L) (v : Fin 12) : 3 ≤ degree L v := by
  have hsum := E19H4Analytic.deg_L2_add_sum_L3_12 L h.size h.linear h.cover v
  have hf : L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) = (Big L).filter (fun a => v ∈ a) := by
    ext a
    simp [Big, and_assoc]
  have hp : L.filter (fun a => a.card = 2 ∧ v ∈ a) = (Small L).filter (fun a => v ∈ a) := by
    ext a
    simp [Small, and_assoc]
  rw [hf, hp] at hsum
  have hle : (∑ a ∈ (Big L).filter (fun a => v ∈ a), (a.card - 1)) ≤ 4 * largeDegree L v := by
    calc
      _ ≤ ∑ _a ∈ (Big L).filter (fun a => v ∈ a), 4 := by
        refine sum_le_sum fun a ha => ?_
        have haL : a ∈ L := (mem_filter.mp (show a ∈ L.filter _ from (mem_filter.mp ha).1)).1
        have := h.upper a haL
        omega
      _ = _ := by simp [largeDegree, degree, Nat.mul_comm]
  have hd := degree_split h.size v
  have hle' : 11 ≤ pairDegree L v + 4 * largeDegree L v := by
    rw [← hsum]
    exact Nat.add_le_add_left hle _
  omega

theorem high_card_bound {L M S : Family} (h : Frame L) (hc : MinCritical L M S) :
    2 ≤ (high S).card ∧ (high S).card ≤ 7 := by
  obtain ⟨hsm, hml, hn, hm⟩ := hc
  have hs := hsm.trans hml
  have hlo := E19H4H1Kempe.h8_card_ge_two_fin12 L S h.size h.linear h.cover h.upper h.card_upper hs hn hm
  refine ⟨hlo, ?_⟩
  let U := high S
  have hhi : 8 * U.card ≤ ∑ v ∈ U, degree S v := by
    calc
      _ = ∑ _v ∈ U, 8 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => (mem_filter.mp hv).2
  have hvol := volume_upper h hs
  have hle : (∑ v ∈ U, degree S v) ≤ volume S := by
    rw [sum_degree]
    exact sum_le_sum fun _ _ => card_le_card inter_subset_left
  have hUL : 8 * U.card ≤ ∑ v ∈ U, degree L v := by
    refine hhi.trans (sum_le_sum fun v _ => ?_)
    exact card_le_card (filter_subset_filter _ hs)
  have hWL : 3 * (12 - U.card) ≤ ∑ v ∈ univ \ U, degree L v := by
    calc
      _ = ∑ _v ∈ univ \ U, 3 := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin,
          Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => full_min_degree h v
  have hT : (∑ v ∈ U, degree L v) + (∑ v ∈ univ \ U, degree L v) = volume L := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U), sum_degree]
    simp [volume]
  have hLv := volume_upper h (Subset.rfl : L ⊆ L)
  have hUc : U.card ≤ 12 := (card_le_univ U).trans_eq (Fintype.card_fin 12)
  have hU : U.card ≤ 9 := by omega
  have hI := high_incidence h hs U
  have ht : ∑ b ∈ S, (b ∩ U).card ≤ S.card + ∑ b ∈ S, (b ∩ U).card.choose 2 := by
    rw [← show ∑ _b ∈ S, (1 : ℕ) = S.card by simp, ← sum_add_distrib]
    refine sum_le_sum fun b hb => ?_
    have hB := (card_le_card (show b ∩ U ⊆ b from inter_subset_left)).trans (h.upper b (hs hb))
    interval_cases (b ∩ U).card <;> decide
  have hSc := (card_le_card hs).trans h.card_upper
  rw [← sum_degree] at ht
  change U.card ≤ 7
  by_contra hn
  have htight : 8 ≤ U.card := by omega
  interval_cases U.card
  · change (∑ b ∈ S, (b ∩ U).card.choose 2) ≤ 28 at hI
    omega
  · change (∑ b ∈ S, (b ∩ U).card.choose 2) ≤ 36 at hI
    omega

theorem pair_rule {L M S : Family} (h : Frame L) (hc : MinCritical L M S)
    {x y : Fin 12} (hne : x ≠ y) (he : ({x,y} : Block) ∈ S) :
    let p := 13 - degree S x
    let q := 13 - degree S y
    let r := degree S x + degree S y - 14
    14 ≤ degree S x + degree S y ∧
    p * (q + 1) + q * (p + 1) + 4 * r + 2 ≤ volume S := by
  obtain ⟨hs, hl, hn, hm⟩ := hc
  obtain ⟨h14, _, _, hv, _⟩ := E19H4H1Kempe.kempe_rule1_fin12 L S
    h.size h.linear h.cover (hs.trans hl) hn hm hne he
  have hv2 : 2 ≤ volume S := by
    have h := single_le_sum (f := fun b : Block => b.card) (fun _ _ => Nat.zero_le _) he
    simpa only [card_pair hne] using h
  change 14 ≤ degree S x + degree S y at h14
  change (13 - degree S x) * (13 - degree S y + 1) +
    (13 - degree S y) * (13 - degree S x + 1) +
    4 * (degree S x + degree S y - 14) ≤ volume S - 2 at hv
  exact ⟨h14, by omega⟩

theorem pairs_touch_high {L M S : Family} (h : Frame L) (hc : MinCritical L M S)
    {x y : Fin 12} (hne : x ≠ y) (he : ({x,y} : Block) ∈ S) :
    x ∈ high S ∨ y ∈ high S := by
  have hvol := volume_upper h (hc.1.trans hc.2.1)
  obtain ⟨h14, hK⟩ := pair_rule h hc hne he
  by_contra! hn
  have hx : degree S x < 8 := by simpa only [high, mem_filter, mem_univ, true_and, not_le] using hn.1
  have hy : degree S y < 8 := by simpa only [high, mem_filter, mem_univ, true_and, not_le] using hn.2
  have ex : degree S x = 7 := by omega
  have ey : degree S y = 7 := by omega
  rw [ex, ey] at hK
  omega


private def neighbors (S : Family) (x : Fin 12) : Block :=
  univ.filter fun y => x ≠ y ∧ ({x,y} : Block) ∈ S

private lemma neighbors_card (S : Family) (x : Fin 12) : (neighbors S x).card = pairDegree S x := by
  apply card_bij (fun y _ => ({x,y} : Block))
  · intro y hy
    obtain ⟨_, hne, hs⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs, card_pair hne⟩, by simp⟩
  · intro y hy z hz he
    have hne := (mem_filter.mp hy).2.1
    have hm : y ∈ ({x,z} : Block) := he ▸ (by simp : y ∈ ({x,y} : Block))
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_left hne.symm
  · intro e he
    change e ∈ (S.filter fun b => b.card = 2).filter (fun b => x ∈ b) at he
    simp only [mem_filter] at he
    obtain ⟨⟨heS, he2⟩, hxe⟩ := he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact ⟨v, mem_filter.mpr ⟨mem_univ _, huv, heS⟩, rfl⟩
    · rw [pair_comm] at heS
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, huv.symm, heS⟩, pair_comm _ _⟩

private lemma pair_lower {L S : Family} (h : Frame L) (hs : S ⊆ L) (v : Fin 12) :
    2 * degree S v ≤ 11 + pairDegree S v := by
  have hb := degree_budget h hs v
  have hl := degree_split (S := S) (fun a ha => h.size a (hs ha)) v
  omega

private lemma pentad_budget {L S : Family} (h : Frame L) (hs : S ⊆ L)
    {B : Block} (hB : B ∈ L) (h5 : B.card = 5) {v : Fin 12} (hv : v ∈ B) :
    degree S v + largeDegree S v ≤ 9 := by
  have hsum := E19H4Analytic.deg_L2_add_sum_L3_12 L h.size h.linear h.cover v
  have hf : L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) = (Big L).filter (fun a => v ∈ a) := by
    ext a
    simp [Big, and_assoc]
  have hp : L.filter (fun a => a.card = 2 ∧ v ∈ a) = (Small L).filter (fun a => v ∈ a) := by
    ext a
    simp [Small, and_assoc]
  rw [hf, hp] at hsum
  set D := (Big L).filter (fun a => v ∈ a)
  have hBD : B ∈ D := mem_filter.mpr ⟨mem_filter.mpr ⟨hB, by omega⟩, hv⟩
  have hi : ∀ a ∈ D.erase B, 2 ≤ a.card - 1 := by
    intro a ha
    have := (mem_filter.mp (show a ∈ L.filter _ from (mem_filter.mp (mem_of_mem_erase ha)).1)).2
    omega
  have hLeak : 2 * (D.erase B).card ≤ ∑ a ∈ D.erase B, (a.card - 1) := by
    calc
      _ = ∑ _a ∈ D.erase B, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum hi
  have hsumB := add_sum_erase D (fun a => a.card - 1) hBD
  have hcardB := card_erase_add_one hBD
  change pairDegree L v + ∑ a ∈ D, (a.card - 1) = 11 at hsum
  change (D.erase B).card + 1 = largeDegree L v at hcardB
  have hsplit := degree_split h.size v
  have hd : degree S v ≤ degree L v := card_le_card (filter_subset_filter _ hs)
  have hl : largeDegree S v ≤ largeDegree L v :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ hs))
  omega

private lemma bound_volume {S : Family} (U : Block) (A B : ℕ)
    (ha : ∀ v ∈ U, degree S v ≤ A) (hb : ∀ v ∉ U, degree S v ≤ B) :
    volume S ≤ U.card * A + (12 - U.card) * B := by
  have hsplit : (∑ v ∈ U, degree S v) + (∑ v ∈ univ \ U, degree S v) = volume S := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U), sum_degree]
    simp [volume]
  have hA : ∑ v ∈ U, degree S v ≤ U.card * A := by
    calc
      _ ≤ ∑ _v ∈ U, A := sum_le_sum ha
      _ = _ := by simp
  have hB : ∑ v ∈ univ \ U, degree S v ≤ (12 - U.card) * B := by
    calc
      _ ≤ ∑ _v ∈ univ \ U, B := sum_le_sum fun v hv => hb v (mem_sdiff.mp hv).2
      _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ U), card_univ,
          Fintype.card_fin]
  omega

theorem two_high_are_ten {L M S : Family} (h : Frame L) (hc : MinCritical L M S)
    (htwo : (high S).card = 2) : ∀ v ∈ high S, degree S v = 10 := by
  have hs := hc.1.trans hc.2.1
  have hb (v : Fin 12) (hv : v ∉ high S) : pairDegree S v ≤ 2 := by
    rw [← neighbors_card S v, ← htwo]
    apply card_le_card
    intro u hu
    obtain ⟨_, hne, he⟩ := mem_filter.mp hu
    exact (pairs_touch_high h hc hne he).resolve_left hv
  have hlo (v : Fin 12) (hv : v ∉ high S) : degree S v ≤ 6 := by
    have := pair_lower h hs v
    have := hb v hv
    omega
  have h80 := bound_volume (high S) 10 6 (fun v _ => degree_upper h hs v) hlo
  rw [htwo] at h80
  have h9 (v : Fin 12) (hv : v ∈ high S) : 9 ≤ degree S v := by
    have h8 := (mem_filter.mp hv).2
    by_contra hn
    have heq : degree S v = 8 := by omega
    have hv5 : 5 ≤ pairDegree S v := by have := pair_lower h hs v; omega
    have hsub : neighbors S v ⊆ high S := by
      intro u hu
      obtain ⟨_, hne, he⟩ := mem_filter.mp hu
      by_contra hn
      have hul := hlo u hn
      obtain ⟨h14, hK⟩ := pair_rule h hc hne he
      rw [heq] at h14 hK
      have hu6 : degree S u = 6 := by omega
      rw [hu6] at hK
      omega
    have hh := card_le_card hsub
    rw [neighbors_card, htwo] at hh
    omega
  obtain ⟨B, hB, h5⟩ := h.pentad
  have hBdegree (v : Fin 12) (hv : v ∈ B) : degree S v ≤ 5 := by
    have hBbud := pentad_budget h hs hB h5 hv
    have hsplit := degree_split (S := S) (fun a ha => h.size a (hs ha)) v
    have hno (hj : v ∈ high S) : False := by
      have hi := h9 v hj
      have hs' : largeDegree L v ≥ 1 := card_pos.mpr
        ⟨B, mem_filter.mpr ⟨mem_filter.mpr ⟨hB, by omega⟩, hv⟩⟩
      have hBbud' := pentad_budget h (Subset.rfl : L ⊆ L) hB h5 hv
      have hle : degree S v ≤ degree L v := card_le_card (filter_subset_filter _ hs)
      omega
    have hlow := hb v hno
    omega
  have hBdisj : Disjoint (high S) B := by
    rw [disjoint_left]
    intro v hv hBv
    have h := h9 v hv
    have := hBdegree v hBv
    omega
  let W := univ \ (high S ∪ B)
  have hWB : (high S ∪ B).card = 7 := by rw [card_union_of_disjoint hBdisj, htwo, h5]
  have hW : W.card = 5 := by
    rw [show W = univ \ (high S ∪ B) from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, hWB]
  have hvol : volume S ≤ 75 := by
    have hEq : ((high S ∪ B) ∪ W) = univ := union_sdiff_of_subset (subset_univ _)
    rw [← show ∑ v ∈ (univ : Block), degree S v = volume S by rw [sum_degree]; simp [volume],
      ← hEq, sum_union disjoint_sdiff, sum_union hBdisj]
    change (∑ v ∈ high S, degree S v) + (∑ v ∈ B, degree S v) +
      (∑ v ∈ W, degree S v) ≤ 75
    have h1 : ∑ v ∈ high S, degree S v ≤ 20 := by
      calc
        _ ≤ ∑ _v ∈ high S, 10 := sum_le_sum fun v _ => degree_upper h hs v
        _ = _ := by simp [htwo]
    have h2 : ∑ v ∈ B, degree S v ≤ 25 := by
      calc
        _ ≤ ∑ _v ∈ B, 5 := sum_le_sum hBdegree
        _ = _ := by simp [h5]
    have h3 : ∑ v ∈ W, degree S v ≤ 30 := by
      calc
        _ ≤ ∑ _v ∈ W, 6 := sum_le_sum fun v hv => hlo v
          (fun hm => (mem_sdiff.mp hv).2 (mem_union_left _ hm))
        _ = _ := by simp [hW]
    omega
  intro v hv
  have hv10 := degree_upper h hs v
  have hv9 := h9 v hv
  by_contra hne
  have hvd : degree S v = 9 := by omega
  have hv7 : 7 ≤ pairDegree S v := by have := pair_lower h hs v; omega
  have hvB : v ∉ B := (disjoint_left.mp hBdisj) hv
  have hNsub : neighbors S v ⊆ (univ \ B).erase v := by
    intro u hu
    obtain ⟨_, hne, he⟩ := mem_filter.mp hu
    refine mem_erase.mpr ⟨hne.symm, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    intro huB
    have hul := hBdegree u huB
    obtain ⟨h14, hK⟩ := pair_rule h hc hne he
    rw [hvd] at h14 hK
    have hu5 : degree S u = 5 := by omega
    rw [hu5] at hK
    omega
  have hcard := card_le_card hNsub
  rw [neighbors_card, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hvB⟩),
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h5] at hcard
  omega

end E19HighPairs

namespace E19HighPairs

open private Space IsLinSpace IsLinSpace.mk IsProper Colorable inc deg L3 E2 H8
  colorable_iff_subtype color_two_stars_of_s3_le12 identities_12
  space_card_eq_E2_add_L3 deg_eq_E2_add_L3 deg_E2_add_two_L3_le_11
  inc_star1_card_le_one g2_card_lower_bounds
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open Finset
open scoped Classical

private def fiber (K : Space) (c : Block → Fin 12) (i : Fin 12) : Space :=
  K.filter (fun b => c b = i)

private lemma pairing (K : Space) (hK : 12 ≤ K.card)
    (hs : ∀ b ∈ K, 3 ≤ b.card)
    (hl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : Block → Fin 12, IsProper K c ∧
      (∀ i, (fiber K c i).card ≤ 2) ∧
      (∀ i, 1 ≤ (fiber K c i).card) := by
  obtain ⟨c, hc, hm⟩ := E19Wave5.pair_color_le2_of_n_le_cutoff (r := 3) K
    (by decide) (by decide) hs hl
  let c₀ : Block → Fin 12 := fun b => if hb : b ∈ K then c ⟨b, hb⟩ else 0
  let good (f : Block → Fin 12) := IsProper K f ∧ ∀ i, (fiber K f i).card ≤ 2
  have hc₀ : good c₀ := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hi
      simpa [c₀, ha, hb] using hc ⟨a, ha⟩ ⟨b, hb⟩ (by simpa using hab) hi
    · intro i
      have heq : (K.attach.filter fun b => c b = i).image Subtype.val = fiber K c₀ i := by
        ext b
        simp only [mem_image, mem_filter, mem_attach, true_and, fiber]
        constructor
        · rintro ⟨⟨b, hb⟩, hci, rfl⟩
          exact ⟨hb, by simpa [c₀, hb] using hci⟩
        · rintro ⟨hb, hci⟩
          exact ⟨⟨b, hb⟩, by simpa [c₀, hb] using hci, rfl⟩
      rw [← heq, card_image_of_injective _ Subtype.val_injective]
      exact hm i
  let C := (range 13).filter fun n => ∃ f, good f ∧ (K.image f).card = n
  have hC (f : Block → Fin 12) (hf : good f) : (K.image f).card ∈ C := by
    have hcard := card_le_univ (K.image f)
    rw [Fintype.card_fin] at hcard
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), f, hf, rfl⟩
  obtain ⟨n, hn, hmax⟩ := exists_max_image C id ⟨_, hC c₀ hc₀⟩
  obtain ⟨f, ⟨hfP, hf2⟩, hfn⟩ := (mem_filter.mp hn).2
  refine ⟨f, hfP, hf2, ?_⟩
  intro i
  by_contra hi
  have hi0 : i ∉ K.image f := by
    rintro hi'
    obtain ⟨b, hb, hbi⟩ := mem_image.mp hi'
    exact hi (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hbi⟩⟩)
  have him : (K.image f).card < 12 := by
    have hsub : K.image f ⊆ univ.erase i := fun j hj =>
      mem_erase.mpr ⟨fun h => hi0 (h ▸ hj), mem_univ _⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, b, hb, hab, habf⟩ :=
    exists_ne_map_eq_of_card_image_lt (show (K.image f).card < K.card by omega)
  let g : Block → Fin 12 := fun x => if x = a then i else f x
  have hg : good g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy hint
      by_cases hxa : x = a
      · subst x
        have hya : y ≠ a := hxy.symm
        simpa [g, hya] using (fun h : i = f y => hi0 (mem_image.mpr ⟨y, hy, h.symm⟩))
      · by_cases hya : y = a
        · subst y
          simpa [g, hxa] using (fun h : f x = i => hi0 (mem_image.mpr ⟨x, hx, h⟩))
        · simpa [g, hxa, hya] using hfP x hx y hy hxy hint
    · intro j
      by_cases hji : j = i
      · subst j
        have hsub : fiber K g i ⊆ {a} := by
          intro x hx
          have hx' := mem_filter.mp hx
          by_cases hxa : x = a
          · simp [hxa]
          · exact (hi0 (mem_image.mpr ⟨x, hx'.1, by simpa [g, hxa] using hx'.2⟩)).elim
        exact (card_le_card hsub).trans (by simp)
      · have hsub : fiber K g j ⊆ fiber K f j := by
          intro x hx
          obtain ⟨hxK, hxj⟩ := mem_filter.mp hx
          by_cases hxa : x = a
          · exact (hji (by simpa [g, hxa] using hxj.symm)).elim
          · exact mem_filter.mpr ⟨hxK, by simpa [g, hxa] using hxj⟩
        exact (card_le_card hsub).trans (hf2 j)
  have hsub : insert i (K.image f) ⊆ K.image g := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_image.mpr ⟨a, ha, by simp [g]⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      by_cases hxa : x = a
      · subst x
        exact mem_image.mpr ⟨b, hb, by simpa [g, hab.symm] using habf.symm⟩
      · exact mem_image.mpr ⟨x, hx, by simp [g, hxa]⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hi0] at this
  have hmaxg := hmax _ (hC g hg)
  change (K.image g).card ≤ n at hmaxg
  omega

private lemma pair_surplus {K : Space} {c : Block → Fin 12}
    (hc : ∀ i, 1 ≤ (fiber K c i).card) (B : Finset (Fin 12))
    (hB : ∀ i ∈ B, 2 ≤ (fiber K c i).card) :
    12 + B.card ≤ K.card := by
  have hf : ∑ i : Fin 12, (fiber K c i).card = K.card :=
    (card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)).symm
  have h := sum_le_sum (s := (univ : Finset (Fin 12)))
    (f := fun i => 1 + if i ∈ B then 1 else 0)
    (g := fun i => (fiber K c i).card) (fun i _ => by
      split_ifs with hi
      · exact hB i hi
      · simpa using hc i)
  simpa [hf, sum_add_distrib, sum_boole, filter_mem_eq_inter] using h

private lemma pair_of_inc {S : Space} {v : Fin 12} {b : Block} (hb : b ∈ inc (E2 S) v) :
    ∃ w : Fin 12, w ≠ v ∧ ({v, w} : Block) = b := by
  have hb' := mem_filter.mp hb
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp hb'.1).2
  have hv := hb'.2
  rw [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, pair_comm _ _⟩

private lemma pair_endpoint {v w x : Fin 12} (hw : w ≠ v) (h : ({v, w} : Block) = {v, x}) :
    w = x := by
  have hm : w ∈ ({v, x} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self w)
  simpa [hw] using hm

private lemma inc_union_card {K P : Space} (hd : Disjoint K P) (v : Fin 12) :
    deg (K ∪ P) v = deg K v + (inc P v).card := by
  have heq : inc (K ∪ P) v = inc K v ∪ inc P v := by
    ext b; simp only [inc, mem_filter, mem_union]; tauto
  have hdis : Disjoint (inc K v) (inc P v) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  rw [deg, heq, card_union_of_disjoint hdis]
  rfl

set_option maxHeartbeats 2000000 in
private lemma extend_star {S : Space} {u v : Fin 12} (huv : u ≠ v)
    (hs : ∀ b ∈ S, 2 ≤ b.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (h5 : ∀ b ∈ S, b.card ≤ 5)
    (hv10 : deg S v = 10) (hlarge : deg (L3 S) v = 1)
    (hm14 : (L3 S).card ≤ 14) (h5count : (S.filter fun b => b.card = 5).card ≤ 2)
    (P : Space) (hP : P = ∅ ∨ P = inc (E2 S) u)
    (c : Block → Fin 12) (hc : IsProper (L3 S ∪ P) c)
    (hc1 : ∀ i, 1 ≤ (fiber (L3 S) c i).card) :
    ∃ c' : Block → Fin 12, IsProper ((L3 S ∪ P) ∪ inc (E2 S) v) c' ∧
      ∀ b ∈ L3 S ∪ P, c' b = c b := by
  let M := L3 S ∪ P
  let N : Block := univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S ∧
    ({v, w} : Block) ∉ P
  let k := (inc P v).card
  have hPsub : P ⊆ E2 S := by
    rcases hP with h | h
    · simp [h]
    · rw [h]; exact filter_subset _ _
  have hPu : ∀ b ∈ P, u ∈ b := by
    intro b hb
    rcases hP with h | h
    · simp [h] at hb
    · rw [h, inc, mem_filter] at hb
      exact hb.2
  have hPd : ∀ w, w ≠ u → (inc P w).card ≤ 1 := by
    intro w hwu
    rcases hP with h | h
    · simp [h, inc]
    · rw [h]; exact inc_star1_card_le_one hwu
  have hk : k ≤ 1 := hPd v huv.symm
  have hdis : Disjoint (L3 S) P := by
    rw [disjoint_left]
    intro b hb hb'
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp (hPsub hb')).2
    omega
  have hincP : inc P v ⊆ inc (E2 S) v := filter_subset_filter _ hPsub
  have hn : N.card + k = deg (E2 S) v := by
    have hcard : N.card = ((inc (E2 S) v) \ inc P v).card := by
      refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
      · intro w hw
        have hw' := (mem_filter.mp hw).2
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'.2.1, mem_insert_self _ _⟩,
          fun h => hw'.2.2 (mem_filter.mp h).1⟩
      · intro w hw x _ he
        exact pair_endpoint (mem_filter.mp hw).2.1 he
      · intro b hb
        obtain ⟨w, hw, rfl⟩ := pair_of_inc (mem_sdiff.mp hb).1
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw, (mem_filter.mp (mem_sdiff.mp hb).1).1,
          fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨h, mem_insert_self _ _⟩)⟩, rfl⟩
    rw [hcard, card_sdiff_of_subset hincP]
    have := card_le_card hincP
    change k ≤ deg (E2 S) v at this
    change deg (E2 S) v - k + k = deg (E2 S) v
    omega
  have hrepr : ∀ b ∈ inc (E2 S) v, b ∉ M → ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b := by
    intro b hb hnot
    obtain ⟨w, hw, rfl⟩ := pair_of_inc hb
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw, (mem_filter.mp hb).1,
      fun h => hnot (mem_union_right _ h)⟩⟩, rfl⟩
  have hnot (w : {w // w ∈ N}) : ({v, w.1} : Block) ∉ M := by
    intro hb
    have hw := (mem_filter.mp w.2).2
    rcases mem_union.mp hb with h | h
    · have := (mem_filter.mp h).2
      have := card_pair hw.1.symm
      omega
    · exact hw.2.2 h
  let C : Finset (Fin 12) := univ \ (inc M v).image c
  have hcCard : C.card + deg (L3 S) v + k = 12 := by
    have hinj : Set.InjOn c (inc M v : Set Block) := by
      intro b hb d hd he
      have hb' := mem_filter.mp (mem_coe.mp hb)
      have hd' := mem_filter.mp (mem_coe.mp hd)
      by_contra hh
      exact hc b hb'.1 d hd'.1 hh ⟨v, mem_inter.mpr ⟨hb'.2, hd'.2⟩⟩ he
    dsimp only [C]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn hinj, ← deg, inc_union_card hdis]
    have := card_le_univ ((inc M v).image c)
    rw [Fintype.card_fin, card_image_of_injOn hinj, ← deg, inc_union_card hdis] at this
    omega
  have hsmall : ∀ w ∈ N, deg M w ≤ 5 := by
    intro w hw
    have hw' := (mem_filter.mp hw).2
    have he : ({v, w} : Block) ∈ inc (E2 S) w :=
      mem_filter.mpr ⟨hw'.2.1, mem_insert_of_mem (mem_singleton_self w)⟩
    have hdeg := deg_E2_add_two_L3_le_11 hs hlin w
    rw [inc_union_card hdis]
    by_cases hp0 : inc P w = ∅
    · have hpos : 0 < deg (E2 S) w := card_pos.mpr ⟨_, he⟩
      simp [hp0]
      omega
    · have hwne : w ≠ u := by
        intro hwu
        subst w
        rcases hP with h | h
        · exact hp0 (by simp [h, inc])
        · exact hw'.2.2 (h.symm ▸ mem_filter.mpr
            ⟨hw'.2.1, mem_insert_of_mem (mem_singleton_self u)⟩)
      have hp1 := hPd w hwne
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hp0
      have hb' := mem_filter.mp hb
      have hbne : b ≠ ({v, w} : Block) := fun eq => hw'.2.2 (eq ▸ hb'.1)
      have hsub : ({b, ({v, w} : Block)} : Space) ⊆ inc (E2 S) w := by
        intro d hd
        rw [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact mem_filter.mpr ⟨hPsub hb'.1, hb'.2⟩
        · exact he
      have hCard := card_le_card hsub
      rw [card_pair hbne, ← deg] at hCard
      omega
  let avail : {w // w ∈ N} → Finset (Fin 12) := fun w =>
    C \ (inc M w.1).image c
  have hhall : ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_cases hT : T = ∅
    · simp [hT]
    let A : Block := T.image Subtype.val
    let B := C \ T.biUnion avail
    have hA : A.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hAsub : A ⊆ N := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      exact w.2
    have hAN := card_le_card hAsub
    have hApos : 0 < A.card := hA.symm ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
    have hBC : B.card = C.card - (T.biUnion avail).card := by
      apply card_sdiff_of_subset
      intro i hi
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hw).1
    have hhit : ∀ i ∈ B, ∀ w ∈ A, i ∈ (inc M w).image c := by
      intro i hi w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      obtain ⟨hiC, hiNot⟩ := mem_sdiff.mp hi
      by_contra hh
      exact hiNot (mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hiC, hh⟩⟩)
    have hB5 : B.card ≤ 5 := by
      obtain ⟨w, hw⟩ := card_pos.mp hApos
      exact (card_le_card (fun i hi => hhit i hi w hw)).trans
        (card_image_le.trans (hsmall w (hAsub hw)))
    have hFc (i : Fin 12) (hi : i ∈ B) :
        A.card ≤ (∑ b ∈ fiber (L3 S) c i, (b ∩ A).card) + 1 := by
      let F := fiber (L3 S) c i
      let D := fiber P c i
      have hD1 : D.card ≤ 1 := by
        refine card_le_one.mpr fun b hb d hd => ?_
        obtain ⟨hbP, hbi⟩ := mem_filter.mp hb
        obtain ⟨hdP, hdi⟩ := mem_filter.mp hd
        by_contra hbd
        exact hc b (mem_union_right _ hbP) d (mem_union_right _ hdP) hbd
          ⟨u, mem_inter.mpr ⟨hPu b hbP, hPu d hdP⟩⟩ (hbi.trans hdi.symm)
      have hDhit : ∀ b ∈ D, (b ∩ A).card ≤ 1 := by
        intro b hb
        have hbP := (mem_filter.mp hb).1
        have huA : u ∉ A := by
          intro hu
          have hnu := (mem_filter.mp (hAsub hu)).2
          rcases hP with h | h
          · simp [h] at hbP
          · exact hnu.2.2 (h.symm ▸ mem_filter.mpr
              ⟨hnu.2.1, mem_insert_of_mem (mem_singleton_self u)⟩)
        have hsub : b ∩ A ⊆ b.erase u := by
          intro x hx
          obtain ⟨hxb, hxA⟩ := mem_inter.mp hx
          exact mem_erase.mpr ⟨fun e => huA (e ▸ hxA), hxb⟩
        have := card_le_card hsub
        rwa [card_erase_of_mem (hPu b hbP), (mem_filter.mp (hPsub hbP)).2] at this
      have hcover : A ⊆ F.biUnion (fun b => b ∩ A) ∪ D.biUnion (fun b => b ∩ A) := by
        intro w hw
        obtain ⟨b, hb, hcbi⟩ := mem_image.mp (hhit i hi w hw)
        obtain ⟨hbM, hwb⟩ := mem_filter.mp hb
        rcases mem_union.mp hbM with hbL | hbP
        · exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL, hcbi⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbP, hcbi⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
      have hDsum : (∑ b ∈ D, (b ∩ A).card) ≤ 1 := by
        calc
          _ ≤ ∑ _b ∈ D, 1 := sum_le_sum hDhit
          _ = D.card := by simp
          _ ≤ 1 := hD1
      have hle := (card_le_card hcover).trans (card_union_le _ _)
      have hFle : (F.biUnion (fun b => b ∩ A)).card ≤ ∑ b ∈ F, (b ∩ A).card := card_biUnion_le
      have hDle : (D.biUnion (fun b => b ∩ A)).card ≤ ∑ b ∈ D, (b ∩ A).card := card_biUnion_le
      change A.card ≤ (∑ b ∈ F, (b ∩ A).card) + 1
      omega
    let D := B.filter fun i => 2 ≤ (fiber (L3 S) c i).card
    have hD : D.card ≤ 2 := by
      have h := pair_surplus hc1 D (fun i hi => (mem_filter.mp hi).2)
      omega
    have hsingleton (i : Fin 12) (hi : i ∈ B) (hiD : i ∉ D) :
        ∃ b ∈ L3 S, c b = i ∧ A.card ≤ b.card + 1 := by
      have hi2 : ¬ 2 ≤ (fiber (L3 S) c i).card := fun h =>
        hiD (mem_filter.mpr ⟨hi, h⟩)
      obtain ⟨b, hb⟩ := card_eq_one.mp (show (fiber (L3 S) c i).card = 1 by
        have := hc1 i
        omega)
      have hbF : b ∈ fiber (L3 S) c i := by simp [hb]
      have hbound := hFc i hi
      rw [hb, sum_singleton] at hbound
      have hle := card_le_card (show b ∩ A ⊆ b from inter_subset_left)
      exact ⟨b, (mem_filter.mp hbF).1, (mem_filter.mp hbF).2, by omega⟩
    have hC10 : 10 ≤ C.card := by omega
    have hAN' : A.card + 2 ≤ C.card := by
      have hsplit := deg_eq_E2_add_L3 hs v
      omega
    have hHall : A.card + B.card ≤ C.card := by
      by_cases ha5 : A.card ≤ 5
      · omega
      by_cases ha6 : A.card = 6
      · have hsub : B \ D ⊆ (S.filter fun b => b.card = 5).image c := by
          intro i hi
          obtain ⟨b, hb, hc, hA⟩ := hsingleton i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
          have hbS := (mem_filter.mp hb).1
          have hbc := h5 b hbS
          exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hbS, by omega⟩, hc⟩
        have hrest := (card_le_card hsub).trans (card_image_le.trans h5count)
        have hsd : (B \ D).card = B.card - D.card := card_sdiff_of_subset (filter_subset _ _)
        omega
      · have hsub : B ⊆ D := by
          intro i hi
          by_contra hiD
          obtain ⟨b, hb, _, hA⟩ := hsingleton i hi hiD
          have := h5 b (mem_filter.mp hb).1
          omega
        have := card_le_card hsub
        omega
    omega
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c' : Block → Fin 12 := fun b =>
    if b ∈ M then c b else
    if he : ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b then f he.choose else 0
  have hc'M : ∀ b ∈ M, c' b = c b := by
    intro b hb
    simp [c', hb]
  have hc'edge (w : {w // w ∈ N}) : c' ({v, w.1} : Block) = f w := by
    have he : ∃ z : {w // w ∈ N}, ({v, z.1} : Block) = {v, w.1} := ⟨w, rfl⟩
    have heq : he.choose = w := Subtype.ext
      (pair_endpoint (mem_filter.mp he.choose.2).2.1 he.choose_spec)
    dsimp only [c']
    rw [if_neg (hnot w), dif_pos he, heq]
  have hc_cross (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
      (hint : (a ∩ ({v, w.1} : Block)).Nonempty) : c a ≠ f w := by
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    have hw := mem_sdiff.mp (hf w)
    intro heq
    rcases hx.2 with rfl | rfl
    · exact (mem_sdiff.mp hw.1).2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx.1⟩, heq⟩)
    · exact hw.2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx.1⟩, heq⟩)
  refine ⟨c', ?_, hc'M⟩
  intro a ha b hb hab hint
  by_cases haM : a ∈ M <;> by_cases hbM : b ∈ M
  · rw [hc'M a haM, hc'M b hbM]
    exact hc a haM b hbM hab hint
  · obtain ⟨w, rfl⟩ := hrepr b ((mem_union.mp hb).resolve_left hbM) hbM
    rw [hc'M a haM, hc'edge w]
    exact hc_cross a haM w hint
  · obtain ⟨w, rfl⟩ := hrepr a ((mem_union.mp ha).resolve_left haM) haM
    rw [hc'edge w, hc'M b hbM]
    exact (hc_cross b hbM w (by rwa [inter_comm])).symm
  · obtain ⟨w, rfl⟩ := hrepr a ((mem_union.mp ha).resolve_left haM) haM
    obtain ⟨z, rfl⟩ := hrepr b ((mem_union.mp hb).resolve_left hbM) hbM
    rw [hc'edge w, hc'edge z]
    exact fun h => hab (congrArg (fun x : {w // w ∈ N} => ({v, x.1} : Block)) (hfinj h))

/-- A minimum counterexample cannot have just two points of degree at least eight. -/
theorem no_two_high {L M S : Space} (h : Frame L) (hc : MinCritical L M S)
    (h5count : (L.filter fun b => b.card = 5).card ≤ 2)
    (htwo : (high S).card = 2) : False := by
  have hs := hc.1.trans hc.2.1
  have hL : IsLinSpace L := IsLinSpace.mk h.size h.linear h.cover
  have hsz : ∀ a ∈ S, 2 ≤ a.card := fun a ha => h.size a (hs ha)
  have hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => h.linear a (hs ha) b (hs hb)
  have hupp : ∀ a ∈ S, a.card ≤ 5 := fun a ha => h.upper a (hs ha)
  have hvc : ∀ e ∈ E2 S, ∃ v ∈ H8 S, v ∈ e := by
    intro e he
    obtain ⟨x, y, hne, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases pairs_touch_high h hc hne (mem_filter.mp he).1 with hx | hy
    · exact ⟨x, hx, by simp⟩
    · exact ⟨y, hy, by simp⟩
  obtain ⟨u, v, huv, hEq⟩ := card_eq_two.mp htwo
  have hcov : S = (L3 S ∪ inc (E2 S) u) ∪ inc (E2 S) v := by
    ext b
    constructor
    · intro hb
      by_cases hb3 : 3 ≤ b.card
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb, hb3⟩))
      · have h2 : b.card = 2 := by have := hsz b hb; omega
        have he : b ∈ E2 S := mem_filter.mpr ⟨hb, h2⟩
        obtain ⟨w, hw, hwb⟩ := hvc b he
        change w ∈ high S at hw
        rw [hEq, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, hwb⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨he, hwb⟩)
    · rintro hb
      rcases mem_union.mp hb with hb | hb
      · rcases mem_union.mp hb with hb | hb
        · exact (mem_filter.mp hb).1
        · exact (mem_filter.mp (mem_filter.mp hb).1).1
      · exact (mem_filter.mp (mem_filter.mp hb).1).1
  by_cases h12 : (L3 S).card ≤ 12
  · exact hc.2.2.1 (color_two_stars_of_s3_le12 hL hs huv h12 hcov)
  have hu : u ∈ high S := hEq.symm ▸ mem_insert_self u {v}
  have hv : v ∈ high S := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self v)
  have hten (w : Fin 12) (hw : w ∈ high S) : deg S w = 10 := two_high_are_ten h hc htwo w hw
  have hparts (w : Fin 12) (hw : w ∈ high S) :
      deg (E2 S) w = 9 ∧ deg (L3 S) w = 1 := by
    have hsplit := deg_eq_E2_add_L3 hsz w
    have hpair := pair_lower h hs w
    have htenw := hten w hw
    have hsup := E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L h.size h.linear h.cover h.full w
    have hsub := card_le_card (filter_subset_filter (fun e : Block => w ∈ e)
      (filter_subset_filter (fun e : Block => e.card = 2) hs))
    change deg (E2 S) w ≤ deg (E2 L) w at hsub
    have hsup' : deg (E2 L) w ≤ 9 := by
      simpa only [deg, inc, E2, filter_filter] using hsup
    change 2 * deg S w ≤ 11 + deg (E2 S) w at hpair
    omega
  have hpairs : 17 ≤ (E2 L).card := by
    have hb := (g2_card_lower_bounds hlin hvc).2
    change 2 * (∑ w ∈ high S, deg (E2 S) w) ≤
      2 * (E2 S).card + (high S).card * ((high S).card - 1) at hb
    have hsum : (∑ w ∈ high S, deg (E2 S) w) = 18 := by
      rw [sum_congr rfl (fun w hw => (hparts w hw).1)]
      simp [htwo]
    rw [hsum, htwo] at hb
    have hle := card_le_card (filter_subset_filter (fun b : Block => b.card = 2) hs)
    change (E2 S).card ≤ (E2 L).card at hle
    omega
  have hm14 : (L3 S).card ≤ 14 := by
    obtain ⟨hcount, hpair, _⟩ := identities_12 hL h.upper
    have h5 : 1 ≤ (L.filter fun b => b.card = 5).card := by
      obtain ⟨b, hb, hb5⟩ := h.pentad
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb5⟩⟩
    have hl3 := space_card_eq_E2_add_L3 h.size
    have hsub := card_le_card (filter_subset_filter (fun b : Block => 3 ≤ b.card) hs)
    change (L3 S).card ≤ (L3 L).card at hsub
    change (E2 L).card + _ + _ + _ = _ at hcount
    change (E2 L).card + 3 * _ + 6 * _ + 10 * _ = _ at hpair
    omega
  have hS5 := (card_le_card (filter_subset_filter (fun b : Block => b.card = 5) hs)).trans h5count
  obtain ⟨c, hproper, _, hc1⟩ := pairing (L3 S) (by omega)
    (fun _ hb => (mem_filter.mp hb).2)
    (fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  have hc0 : IsProper (L3 S ∪ (∅ : Space)) c := by simpa using hproper
  obtain ⟨c₁, hc₁, heq₁⟩ := extend_star huv.symm hsz hlin hupp (hten u hu) (hparts u hu).2
    hm14 hS5 ∅ (Or.inl rfl) c hc0 hc1
  have hc₁' : IsProper (L3 S ∪ inc (E2 S) u) c₁ := by simpa using hc₁
  have hfiber : ∀ i, 1 ≤ (fiber (L3 S) c₁ i).card := by
    intro i
    have hEq : fiber (L3 S) c₁ i = fiber (L3 S) c i := by
      ext b
      by_cases hb : b ∈ L3 S
      · simp [fiber, hb, heq₁ b (mem_union_left _ hb)]
      · simp [fiber, hb]
    rw [hEq]
    exact hc1 i
  obtain ⟨c₂, hc₂, _⟩ := extend_star huv hsz hlin hupp (hten v hv) (hparts v hv).2
    hm14 hS5 (inc (E2 S) u) (Or.inr rfl) c₁ hc₁' hfiber
  exact hc.2.2.1 ⟨c₂, hcov.symm ▸ hc₂⟩

end E19HighPairs

namespace E19HighPairs

open Finset
open scoped Classical

/-- At seven high points all inequalities in the incidence bound are equalities. -/
theorem seven_high_structure {L M S : Family} (h : Frame L) (hc : MinCritical L M S)
    (h7 : (high S).card = 7) :
    S = L ∧ S.card = 35 ∧
    (∀ v ∈ high S, degree S v = 8) ∧
    (∀ b ∈ S, (b ∩ high S).card = 1 ∨ (b ∩ high S).card = 2) := by
  let U := high S
  have hs := hc.1.trans hc.2.1
  have hdegree : ∀ v ∈ U, 8 ≤ degree S v := fun _ hv => (mem_filter.mp hv).2
  have hL : S.card ≤ 35 := (card_le_card hs).trans h.card_upper
  have hI := high_incidence h hs U
  change U.card = 7 at h7
  rw [h7] at hI
  change (∑ b ∈ S, (b ∩ U).card.choose 2) ≤ 21 at hI
  have hsize (b : Block) (hb : b ∈ S) : (b ∩ U).card ≤ 5 :=
    (card_le_card inter_subset_left).trans (h.upper b (hs hb))
  have hFun (b : Block) (hb : b ∈ S) : (b ∩ U).card ≤ 1 + (b ∩ U).card.choose 2 := by
    have := hsize b hb
    interval_cases (b ∩ U).card <;> decide
  have hconst : ∑ _v ∈ U, (8 : ℕ) = 56 := by simp [h7]
  have hleft := sum_le_sum hdegree
  rw [hconst, sum_degree] at hleft
  have hright := sum_le_sum hFun
  rw [sum_add_distrib] at hright
  simp only [sum_const, smul_eq_mul, mul_one] at hright
  have hc35 : S.card = 35 := by omega
  refine ⟨eq_of_subset_of_card_le hs (by have := h.card_upper; omega), hc35, ?_, ?_⟩
  · intro v hv
    by_contra hv8
    have hlt : 8 < degree S v := by have := hdegree v hv; omega
    have hsum := sum_lt_sum hdegree ⟨v, hv, hlt⟩
    rw [hconst, sum_degree] at hsum
    omega
  · intro b hb
    by_contra! hb12
    have hbsize := hsize b hb
    have hlt : (b ∩ U).card < 1 + (b ∩ U).card.choose 2 := by
      interval_cases (b ∩ U).card <;> first | omega | decide
    have hsum := sum_lt_sum hFun ⟨b, hb, hlt⟩
    rw [sum_add_distrib] at hsum
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    omega

end E19HighPairs

namespace E19HighPairs

open private Space IsLinSpace IsLinSpace.mk identities_12 space_card_eq_E2_add_L3 E2 L3
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
open Finset
open scoped Classical

private abbrev ExactSize (S : Family) (k : ℕ) := S.filter fun b => b.card = k

private lemma point_balance {L : Family} (h : Frame L) (v : Fin 12) :
    2 * degree L v + degree (ExactSize L 4) v + 2 * degree (ExactSize L 5) v =
      11 + pairDegree L v := by
  let T := (Big L).filter fun b => v ∈ b
  have hsum := E19H4Analytic.deg_L2_add_sum_L3_12 L h.size h.linear h.cover v
  have hp : (L.filter fun a => a.card = 2 ∧ v ∈ a).card = pairDegree L v := by
    simp [degree, Small, filter_filter]
  have ht : L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) = T := by
    simp [T, filter_filter]
  rw [hp, ht] at hsum
  have hf (k : ℕ) (hk : 3 ≤ k) : T.filter (fun b => b.card = k) =
      (ExactSize L k).filter (fun b => v ∈ b) := by
    ext b
    simp only [T, Big, ExactSize, mem_filter]
    constructor
    · rintro ⟨⟨⟨hb, _⟩, hv⟩, hbk⟩
      exact ⟨⟨hb, hbk⟩, hv⟩
    · rintro ⟨⟨hb, hbk⟩, hv⟩
      exact ⟨⟨⟨hb, hbk.symm ▸ hk⟩, hv⟩, hbk⟩
  have hcalc : ∑ b ∈ T, (b.card - 1) =
      2 * largeDegree L v + degree (ExactSize L 4) v + 2 * degree (ExactSize L 5) v := by
    calc
      _ = ∑ b ∈ T, (2 + (if b.card = 4 then 1 else 0) + 2 * (if b.card = 5 then 1 else 0)) := by
        refine sum_congr rfl fun b hb => ?_
        have hb' : b ∈ Big L := (mem_filter.mp hb).1
        have hlo := (mem_filter.mp hb').2
        have hhi := h.upper b (mem_filter.mp hb').1
        interval_cases b.card <;> decide
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_boole, hf 4 (by decide),
          hf 5 (by decide)]
        simp [T, degree, Nat.mul_comm 2]
  rw [hcalc] at hsum
  have hd := degree_split h.size v
  omega

private lemma sum_degrees_exact_le {S : Family} {U : Block} (k : ℕ)
    (h : ∀ b ∈ S, (b ∩ U).card ≤ 2) :
    (∑ v ∈ U, degree (ExactSize S k) v) ≤ 2 * (ExactSize S k).card := by
  rw [sum_degree]
  calc
    _ ≤ ∑ _b ∈ ExactSize S k, 2 := sum_le_sum fun b hb => h b (mem_filter.mp hb).1
    _ = _ := by simp [Nat.mul_comm]

private lemma low_degree_ge_four {L : Family} (h : Frame L) (U : Block)
    (h7 : U.card = 7) (h2 : ∀ b ∈ L, (b ∩ U).card ≤ 2)
    {v : Fin 12} (hv : v ∉ U) : 4 ≤ degree L v := by
  have hsub : U ⊆ (L.filter (fun b => v ∈ b)).biUnion (fun b => b ∩ U) := by
    intro w hw
    have hne : v ≠ w := fun he => hv (he.symm ▸ hw)
    obtain ⟨b, hb, hvb, hwb⟩ := h.cover v w hne
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩, mem_inter.mpr ⟨hwb, hw⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  have hle₂ : ∑ b ∈ L.filter (fun b => v ∈ b), (b ∩ U).card ≤ 2 * degree L v := by
    calc
      _ ≤ ∑ _b ∈ L.filter (fun b => v ∈ b), 2 :=
        sum_le_sum fun b hb => h2 b (mem_filter.mp hb).1
      _ = _ := by simp [degree, Nat.mul_comm]
  omega

/-- A minimum counterexample cannot attain the seven-point incidence bound. -/
theorem no_seven_high {L M S : Family} (h : Frame L) (hc : MinCritical L M S)
    (h5count : (ExactSize L 5).card ≤ 2)
    (hbig : 7 ≤ (Big L).card) (h7 : (high S).card = 7) : False := by
  obtain ⟨hsEq, h35, he, hi⟩ := seven_high_structure h hc h7
  subst L
  let U := high S
  let W := (univ : Block) \ U
  let A := W.filter fun v => 0 < pairDegree S v
  have hW : W.card = 5 := by
    simp [W, U, card_sdiff_of_subset, h7]
  have hU8 : ∑ v ∈ U, degree S v = 56 := by
    rw [sum_congr rfl he]
    simp [h7]
  have htotal : (∑ v ∈ W, degree S v) + 56 = volume S := by
    rw [← hU8, add_comm, ← sum_union disjoint_sdiff,
      union_sdiff_of_subset (subset_univ U), sum_degree]
    simp [volume]
  have hlow (v : Fin 12) (hv : v ∈ W) : degree S v ≤ 7 := by
    have h := (mem_sdiff.mp hv).2
    simp only [U, high, mem_filter, mem_univ, true_and, not_le] at h
    omega
  have hneighbor (v : Fin 12) (hv : v ∈ A) :
      6 ≤ degree S v ∧ (volume S ≤ 83 → degree S v = 7) := by
    have hpd := (mem_filter.mp hv).2
    rw [← neighbors_card] at hpd
    obtain ⟨w, hw⟩ := card_pos.mp hpd
    obtain ⟨_, hne, hed⟩ := mem_filter.mp hw
    have hwU := (pairs_touch_high h hc hne hed).resolve_left (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hvd := hlow v (mem_filter.mp hv).1
    obtain ⟨h14, hK⟩ := pair_rule h hc hne hed
    rw [he w hwU] at h14 hK
    have hd6 : 6 ≤ degree S v := by omega
    refine ⟨hd6, fun hvol => ?_⟩
    by_contra hn
    have h6 : degree S v = 6 := by omega
    rw [h6] at hK
    omega
  have hpentad : 1 ≤ (ExactSize S 5).card := by
    obtain ⟨b, hb, hb5⟩ := h.pentad
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb5⟩⟩
  let n₂ := (Small S).card
  let n₃ := (ExactSize S 3).card
  let n₄ := (ExactSize S 4).card
  let n₅ := (ExactSize S 5).card
  obtain ⟨hcard, hpair, hvolume, _, _⟩ :=
    identities_12 (IsLinSpace.mk h.size h.linear h.cover) h.upper
  change n₂ + n₃ + n₄ + n₅ = S.card at hcard
  change n₂ + 3 * n₃ + 6 * n₄ + 10 * n₅ = 66 at hpair
  change 2 * volume S + n₄ + 3 * n₅ = 3 * S.card + 66 at hvolume
  have hsplit := space_card_eq_E2_add_L3 h.size
  change S.card = n₂ + (Big S).card at hsplit
  have hprofiles : (n₂ = 23 ∧ n₄ = 0 ∧ n₅ = 1 ∧ volume S = 84) ∨
      (n₂ = 26 ∧ n₄ = 2 ∧ n₅ = 1 ∧ volume S = 83) ∨
      (n₂ = 28 ∧ n₄ = 1 ∧ n₅ = 2 ∧ volume S = 82) := by
    change 1 ≤ n₅ at hpentad
    change n₅ ≤ 2 at h5count
    have hq3 : n₄ ≤ 3 := by omega
    interval_cases n₅ <;> interval_cases n₄ <;> omega
  rcases hprofiles with h84 | h83or82
  · have hpoint (v : Fin 12) (hv : v ∈ W) : 6 ≤ degree S v := by
      have h4 : degree (ExactSize S 4) v = 0 := by
        have hcard := card_le_card (filter_subset (fun b : Block => v ∈ b) (ExactSize S 4))
        change degree (ExactSize S 4) v ≤ n₄ at hcard
        omega
      have hb := point_balance h v
      have hpos : 0 < pairDegree S v := by omega
      exact (hneighbor v (mem_filter.mpr ⟨hv, hpos⟩)).1
    have hsum := sum_le_sum (s := W) (f := fun _ => 6) hpoint
    simp [hW] at hsum
    omega
  have hvol : volume S ≤ 83 := by rcases h83or82 with h83 | h82 <;> omega
  have hA7 : ∀ v ∈ A, degree S v = 7 := fun v hv => (hneighbor v hv).2 hvol
  have hsize45 (v : Fin 12) :
      degree (ExactSize S 4) v + degree (ExactSize S 5) v ≤ largeDegree S v := by
    let Q := (ExactSize S 4).filter fun b => v ∈ b
    let P := (ExactSize S 5).filter fun b => v ∈ b
    have hdis : Disjoint Q P := by
      rw [disjoint_left]
      intro b hq hp
      have hq4 := (mem_filter.mp (show b ∈ ExactSize S 4 from (mem_filter.mp hq).1)).2
      have hp5 := (mem_filter.mp (show b ∈ ExactSize S 5 from (mem_filter.mp hp).1)).2
      omega
    have hsub : Q ∪ P ⊆ (Big S).filter (fun b => v ∈ b) := by
      intro b hb
      rcases mem_union.mp hb with hbq | hbp
      · have hq := mem_filter.mp hbq
        obtain ⟨hbS, hb4⟩ := mem_filter.mp (show b ∈ ExactSize S 4 from hq.1)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hbS, by omega⟩, hq.2⟩
      · have hp := mem_filter.mp hbp
        obtain ⟨hbS, hb5⟩ := mem_filter.mp (show b ∈ ExactSize S 5 from hp.1)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hbS, by omega⟩, hp.2⟩
    exact (card_union_of_disjoint hdis).symm.trans_le (card_le_card hsub)
  have hpair5 (v : Fin 12) (hv : v ∈ A) : pairDegree S v ≤ 5 := by
    have hs := degree_split h.size v
    have h45 := hsize45 v
    have hb := point_balance h v
    have hv7 := hA7 v hv
    omega
  have h2 (b : Block) (hb : b ∈ S) : (b ∩ U).card ≤ 2 := by
    change (b ∩ high S).card ≤ 2
    rcases hi b hb with h | h <;> omega
  have hAcard : A.card ≤ 2 := by
    have hA' : A ⊆ W := filter_subset _ _
    have hAW : A ∪ (W \ A) = W := union_sdiff_of_subset hA'
    have hcard := card_sdiff_of_subset hA'
    have h7sum : (∑ v ∈ A, degree S v) = 7 * A.card := by
      rw [sum_congr rfl hA7]
      simp [Nat.mul_comm]
    have h4sum : 4 * (W \ A).card ≤ ∑ v ∈ W \ A, degree S v := by
      calc
        _ = ∑ _v ∈ W \ A, 4 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => low_degree_ge_four h U h7 h2 (mem_sdiff.mp (mem_sdiff.mp hv).1).2
    rw [← hAW, sum_union disjoint_sdiff, h7sum] at htotal
    omega
  have hWpair : (∑ v ∈ W, pairDegree S v) ≤ 5 * A.card := by
    have hw (v : Fin 12) (_ : v ∈ W) : pairDegree S v = if 0 < pairDegree S v then pairDegree S v else 0 := by
      split_ifs <;> omega
    rw [sum_congr rfl hw, ← sum_filter]
    calc
      _ ≤ ∑ _v ∈ A, 5 := sum_le_sum hpair5
      _ = _ := by simp [Nat.mul_comm]
  have hpair_total : (∑ v ∈ U, pairDegree S v) + (∑ v ∈ W, pairDegree S v) = 2 * n₂ := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U)]
    change (∑ v ∈ (univ : Block), degree (Small S) v) = _
    rw [sum_degree]
    calc
      _ = ∑ _b ∈ Small S, 2 := sum_congr rfl fun b hb => by simp [(mem_filter.mp hb).2]
      _ = _ := by simp [n₂, Nat.mul_comm]
  have hhigh_pair : (∑ v ∈ U, pairDegree S v) =
      35 + (∑ v ∈ U, degree (ExactSize S 4) v) + 2 * (∑ v ∈ U, degree (ExactSize S 5) v) := by
    have hp (v : Fin 12) (hv : v ∈ U) : pairDegree S v =
        5 + degree (ExactSize S 4) v + 2 * degree (ExactSize S 5) v := by
      have := point_balance h v
      have := he v hv
      omega
    rw [sum_congr rfl hp, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp [U, h7]
  have hq := sum_degrees_exact_le 4 h2
  have hp := sum_degrees_exact_le 5 h2
  change _ ≤ 2 * n₄ at hq
  change _ ≤ 2 * n₅ at hp
  rcases h83or82 with h83 | h82
  · obtain ⟨B, hB, hB5⟩ := h.pentad
    have hpentads : ExactSize S 5 = {B} := by
      have hmem : B ∈ ExactSize S 5 := mem_filter.mpr ⟨hB, hB5⟩
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by
        change n₅ ≤ ({B} : Family).card
        simp [h83.2.2.1])).symm
    have hp_eq : (∑ v ∈ U, degree (ExactSize S 5) v) = (B ∩ U).card := by
      rw [sum_degree, hpentads, sum_singleton]
    have hBU : (B ∩ U).card = 2 := by omega
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (B ∩ U).card by omega)
    obtain ⟨huB, huU⟩ := mem_inter.mp hu
    have hdeg := he u huU
    have hbudget := pentad_budget h (Subset.rfl : S ⊆ S) hB hB5 huB
    have hbig' : 1 ≤ largeDegree S u :=
      card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_filter.mpr ⟨hB, by omega⟩, huB⟩⟩
    have hsplit := degree_split h.size u
    have hu7 : pairDegree S u = 7 := by omega
    have hnB : neighbors S u ⊆ univ \ B := by
      intro v hv
      obtain ⟨_, hne, hE⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨mem_univ _, fun hvB => ?_⟩
      have hsub : ({u, v} : Block) ⊆ B := by
        intro x hx
        rcases mem_insert.mp hx with rfl | h
        · exact huB
        · exact (mem_singleton.mp h).symm ▸ hvB
      have hneB : ({u, v} : Block) ≠ B := fun he => by
        have h2 := card_pair hne
        rw [he, hB5] at h2
        omega
      have hlin := h.linear _ hE B hB hneB
      rw [inter_eq_left.mpr hsub, card_pair hne] at hlin
      omega
    have hnEq : neighbors S u = univ \ B := by
      apply eq_of_subset_of_card_le hnB
      rw [neighbors_card, hu7, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hB5]
    have hout : W \ B ⊆ A := by
      intro v hv
      have hvN : v ∈ neighbors S u :=
        hnEq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
      obtain ⟨_, hne, hed⟩ := mem_filter.mp hvN
      have hmem : u ∈ neighbors S v := mem_filter.mpr ⟨mem_univ _, hne.symm, by
        rwa [pair_comm v u]⟩
      have hpd := card_pos.mpr ⟨u, hmem⟩
      rw [neighbors_card] at hpd
      exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hpd⟩
    have hbound (v : Fin 12) (hv : v ∈ W) : degree S v ≤ if v ∈ A then 7 else 4 := by
      split_ifs with hA
      · exact hlow v hv
      · have hvB : v ∈ B := by
          by_contra hvB
          exact hA (hout (mem_sdiff.mpr ⟨hv, hvB⟩))
        have hbudget := pentad_budget h (Subset.rfl : S ⊆ S) hB hB5 hvB
        have hsplit := degree_split h.size v
        have hz : pairDegree S v = 0 := by
          by_contra hz
          exact hA (mem_filter.mpr ⟨hv, by omega⟩)
        omega
    have hsum := sum_le_sum hbound
    have hC (v : Fin 12) (_ : v ∈ W) :
        (if v ∈ A then 7 else 4) = 4 + 3 * (if v ∈ A then 1 else 0) := by split_ifs <;> decide
    rw [sum_congr rfl hC, sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter,
      inter_eq_right.mpr (filter_subset _ _)] at hsum
    simp only [sum_const, smul_eq_mul, hW] at hsum
    change (∑ v ∈ W, degree S v) ≤ 5 * 4 + 3 * A.card at hsum
    omega
  · omega

end E19HighPairs

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

open private Space Setup Core L3 PairDegree Colorable Core.subset
  Setup.size Setup.linear Setup.covers Setup.upper Setup.five_lower Setup.five_upper
  Setup.lines_upper Setup.support Setup.large_lower
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

open E19HighPairs
open Finset
open scoped Classical

/-- The remaining counterexamples can be studied on a minimum critical family. -/
private def CriticalCase (p : ℕ → Prop) : Prop :=
  ∀ L M S : Space, Setup L → Core L M →
    (∃ v, 7 ≤ PairDegree M v) → Colorable (L3 L) 8 →
    MinCritical L M S → volume S ≤ 84 →
    (∀ e ∈ E19HighPairs.Small S, ∃ v ∈ high S, v ∈ e) →
    p (high S).card → False

/-- The high points have cardinality three. -/
def H1 : Prop := CriticalCase (· = 3)

/-- The high points have cardinality four. -/
def H2 : Prop := CriticalCase (· = 4)

/-- The high points have cardinality five. -/
def H3 : Prop := CriticalCase (· = 5)

/-- The high points have cardinality six. -/
def H4 : Prop := CriticalCase (· = 6)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 L M h core hpair hcol
  by_contra hn
  have hn' : ¬ ∃ f : Finset (Fin 12) → Fin 12,
      ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).Nonempty → f a ≠ f b := by
    rintro ⟨f, hf⟩
    exact hn ⟨fun a => f a.1, fun a b hab hi =>
      hf a.1 a.2 b.1 b.2 (fun eq => hab (Subtype.ext eq)) hi⟩
  obtain ⟨S, hc⟩ := minimal_core (Core.subset core) hn'
  have hpentad : ∃ b ∈ L, b.card = 5 := by
    obtain ⟨b, hb⟩ := card_pos.mp (Setup.five_lower h)
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hFrame : Frame L :=
    ⟨Setup.size h, Setup.linear h, Setup.covers h, Setup.upper h, hpentad,
      Setup.lines_upper h, Setup.support h⟩
  obtain ⟨hlo, hhi⟩ := high_card_bound hFrame hc
  have hne2 : (high S).card ≠ 2 := fun ht => no_two_high hFrame hc (Setup.five_upper h) ht
  have hne7 : (high S).card ≠ 7 := fun ht =>
    no_seven_high hFrame hc (Setup.five_upper h) (Setup.large_lower h) ht
  have hv : volume S ≤ 84 := volume_upper hFrame (hc.1.trans hc.2.1)
  have hvc : ∀ e ∈ E19HighPairs.Small S, ∃ v ∈ high S, v ∈ e := by
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp he).2
    rcases pairs_touch_high hFrame hc hxy (mem_filter.mp he).1 with hx | hy
    · exact ⟨x, hx, by simp⟩
    · exact ⟨y, hy, by simp⟩
  by_cases hthree : (high S).card = 3
  · exact h1 L M S h core hpair hcol hc hv hvc hthree
  by_cases hfour : (high S).card = 4
  · exact h2 L M S h core hpair hcol hc hv hvc hfour
  by_cases hfive : (high S).card = 5
  · exact h3 L M S h core hpair hcol hc hv hvc hfive
  exact h4 L M S h core hpair hcol hc hv hvc (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
