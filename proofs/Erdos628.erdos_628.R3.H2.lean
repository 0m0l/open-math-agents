-- Credit: @longvvy
import OMAReductions.R_Erdos628_erdos_628_R3

/-! Proof of `Erdos628.erdos_628.R3.H2`: separator palette obstruction for vertex-critical graphs. -/

open OMA.R_Erdos628_erdos_628_R3

theorem OMA.solution : OMA.R_Erdos628_erdos_628_R3.H2 := by
  intro V _ _ G W A B χ c hcrit hAW hBW hAne hBne hdisj hanti
  classical
  let Proper (S : Finset V) (f : V → ℕ) : Prop :=
    ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → f p ≠ f q
  have chi_le {S : Finset V} {f : V → ℕ} (hf : Proper S f) : χ S ≤ (S.image f).card :=
    (color_minimum G S).2 ⟨f, hf, rfl⟩
  have chi_spec (S : Finset V) : ∃ f : V → ℕ, Proper S f ∧ (S.image f).card = χ S :=
    (color_minimum G S).1
  have chi_mono {S T : Finset V} (hST : S ⊆ T) : χ S ≤ χ T := by
    obtain ⟨f, hf, hcard⟩ := chi_spec T
    calc χ S ≤ (S.image f).card := chi_le fun p hp q hq => hf p (hST hp) q (hST hq)
      _ ≤ (T.image f).card := Finset.card_le_card (Finset.image_subset_image hST)
      _ = χ T := hcard
  have exists_in_finset (S : Finset V) (T : Finset ℕ) (hcard : χ S ≤ T.card) :
      ∃ f : V → ℕ, Proper S f ∧ S.image f ⊆ T := by
    obtain ⟨g, hg, hgc⟩ := chi_spec S
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (hgc.le.trans hcard)
    let e := Finset.equivOfCardEq hT'card.symm
    let φ : ℕ → ℕ := fun n => if hn : n ∈ S.image g then (e ⟨n, hn⟩).val else 0
    refine ⟨fun x => φ (g x), ?_, ?_⟩
    · intro p hp q hq hadj heq
      have hpm : g p ∈ S.image g := Finset.mem_image_of_mem g hp
      have hqm : g q ∈ S.image g := Finset.mem_image_of_mem g hq
      have hsub : e ⟨g p, hpm⟩ = e ⟨g q, hqm⟩ := by
        apply Subtype.ext
        dsimp only [φ] at heq
        rwa [dif_pos hpm, dif_pos hqm] at heq
      exact hg p hp q hq hadj (congrArg Subtype.val (e.injective hsub))
    · intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      have hxm : g x ∈ S.image g := Finset.mem_image_of_mem g hx
      simp only [φ, hxm, ↓reduceDIte]
      exact hT'sub (e ⟨g x, hxm⟩).property
  let C : Finset V := W \ (A ∪ B)
  let k : ℕ := χ W
  have hk_pos : 1 ≤ k := by
    obtain ⟨a₀, ha₀⟩ := hAne
    have := hcrit a₀ (hAW ha₀)
    omega
  have contra_of_proper (h : V → ℕ) (hh : Proper W h)
      (himg : W.image h ⊆ Finset.range (k - 1)) : False := by
    have hle : k ≤ (Finset.range (k - 1)).card :=
      (chi_le hh).trans (Finset.card_le_card himg)
    rw [Finset.card_range] at hle
    omega
  have no_spare {X Y : Finset V} (hXCW : X ∪ C ⊆ W) (hcover : W ⊆ X ∪ Y ∪ C)
      (hantiXY : ∀ p ∈ X, ∀ q ∈ Y, ¬ G.Adj p q)
      (f : V → ℕ) (hf : Proper (X ∪ C) f) (hfimg : (X ∪ C).image f ⊆ Finset.range (k - 1))
      (hspare : χ Y ≤ (Finset.range (k - 1) \ C.image f).card) : False := by
    obtain ⟨g, hg, hgimg⟩ := exists_in_finset Y (Finset.range (k - 1) \ C.image f) hspare
    let h : V → ℕ := fun x => if x ∈ Y then g x else f x
    have mem_XC {x : V} (hxW : x ∈ W) (hxY : x ∉ Y) : x ∈ X ∪ C := by
      have hx := hcover hxW
      simp only [Finset.mem_union] at hx ⊢
      tauto
    have mem_cases {x : V} (hxW : x ∈ W) : x ∈ X ∨ x ∈ Y ∨ x ∈ C := by
      have hx := hcover hxW
      simp only [Finset.mem_union] at hx
      tauto
    have hprop : Proper W h := by
      intro p hp q hq hadj
      by_cases hpY : p ∈ Y <;> by_cases hqY : q ∈ Y
      · simpa [h, hpY, hqY] using hg p hpY q hqY hadj
      · simp only [h, hpY, hqY, ↓reduceIte]
        have hg_not : g p ∉ C.image f :=
          (Finset.mem_sdiff.mp (hgimg (Finset.mem_image_of_mem g hpY))).2
        rcases Finset.mem_union.mp (mem_XC hq hqY) with hqX | hqC
        · exact (hantiXY q hqX p hpY hadj.symm).elim
        · exact fun heq => hg_not (heq ▸ Finset.mem_image_of_mem f hqC)
      · simp only [h, hpY, hqY, ↓reduceIte]
        have hg_not : g q ∉ C.image f :=
          (Finset.mem_sdiff.mp (hgimg (Finset.mem_image_of_mem g hqY))).2
        rcases Finset.mem_union.mp (mem_XC hp hpY) with hpX | hpC
        · exact (hantiXY p hpX q hqY hadj).elim
        · exact fun heq => hg_not (heq.symm ▸ Finset.mem_image_of_mem f hpC)
      · simpa [h, hpY, hqY] using hf p (mem_XC hp hpY) q (mem_XC hq hqY) hadj
    have himg : W.image h ⊆ Finset.range (k - 1) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      by_cases hxY : x ∈ Y
      · simp only [h, hxY, ↓reduceIte]
        exact (Finset.mem_sdiff.mp (hgimg (Finset.mem_image_of_mem g hxY))).1
      · simp only [h, hxY, ↓reduceIte]
        exact hfimg (Finset.mem_image_of_mem f (mem_XC hx hxY))
    exact contra_of_proper h hprop himg
  have hcoverAB : W ⊆ A ∪ B ∪ C := by
    intro x hx
    by_cases h : x ∈ A ∪ B
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have hcoverBA : W ⊆ B ∪ A ∪ C := by rwa [Finset.union_comm B A]
  have hantiBA : ∀ p ∈ B, ∀ q ∈ A, ¬ G.Adj p q := fun p hp q hq h => hanti q hq p hp h.symm
  have hAC_eq : W \ B = A ∪ C := by
    ext x
    simp only [C, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxW, hxB⟩
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hxW, fun h => h.elim hxA hxB⟩
    · rintro (hxA | ⟨hxW, hxAB⟩)
      · exact ⟨hAW hxA, Finset.disjoint_left.mp hdisj hxA⟩
      · exact ⟨hxW, fun hxB => hxAB (Or.inr hxB)⟩
  have hBC_eq : W \ A = B ∪ C := by
    ext x
    simp only [C, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxW, hxA⟩
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hxW, fun h => h.elim hxA hxB⟩
    · rintro (hxB | ⟨hxW, hxAB⟩)
      · exact ⟨hBW hxB, Finset.disjoint_right.mp hdisj hxB⟩
      · exact ⟨hxW, fun hxA => hxAB (Or.inl hxA)⟩
  have hchi_AC : χ (A ∪ C) ≤ k - 1 := by
    obtain ⟨b₀, hb₀⟩ := hBne
    have hsub : A ∪ C ⊆ W.erase b₀ := by
      rw [← hAC_eq]
      intro x hx
      obtain ⟨hxW, hxB⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ hb₀), hxW⟩
    have := chi_mono hsub
    have := hcrit b₀ (hBW hb₀)
    omega
  have hchi_BC : χ (B ∪ C) ≤ k - 1 := by
    obtain ⟨a₀, ha₀⟩ := hAne
    have hsub : B ∪ C ⊆ W.erase a₀ := by
      rw [← hBC_eq]
      intro x hx
      obtain ⟨hxW, hxA⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hxA (h ▸ ha₀), hxW⟩
    have := chi_mono hsub
    have := hcrit a₀ (hAW ha₀)
    omega
  have key1 {X Y : Finset V} (hXCW : X ∪ C ⊆ W) (hYne : Y.Nonempty)
      (hcover : W ⊆ X ∪ Y ∪ C) (hantiXY : ∀ p ∈ X, ∀ q ∈ Y, ¬ G.Adj p q)
      (hchiXC : χ (X ∪ C) ≤ k - 1) (hchiY : χ Y ≤ k - 1) : k + 1 ≤ χ (Y ∪ C) + C.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨f, hf, hfimg⟩ := exists_in_finset (X ∪ C) (Finset.range (k - 1))
      (by simpa [Finset.card_range] using hchiXC)
    have hCf_sub : C.image f ⊆ Finset.range (k - 1) :=
      (Finset.image_subset_image Finset.subset_union_right).trans hfimg
    have hCf_le : (C.image f).card ≤ C.card := Finset.card_image_le
    by_cases hltC : (C.image f).card < C.card
    · have hspare : χ Y ≤ (Finset.range (k - 1) \ C.image f).card := by
        have h1 : χ Y ≤ χ (Y ∪ C) := chi_mono Finset.subset_union_left
        rw [Finset.card_sdiff_of_subset hCf_sub, Finset.card_range]
        omega
      exact no_spare hXCW hcover hantiXY f hf hfimg hspare
    · have hCf_eq : (C.image f).card = C.card := le_antisymm hCf_le (Nat.le_of_not_lt hltC)
      by_cases hCne : C.Nonempty
      · have hinj_f : Set.InjOn f (C : Set V) := Finset.injOn_of_card_image_eq hCf_eq
        obtain ⟨g, hg, hgc⟩ := chi_spec (Y ∪ C)
        let Gcols : Finset ℕ := (Y ∪ C).image g
        let Used : Finset ℕ := C.image g
        let Only : Finset ℕ := Gcols \ Used
        have hUsed_sub : Used ⊆ Gcols := Finset.image_subset_image Finset.subset_union_right
        have hUsed_pos : 1 ≤ Used.card := Finset.card_pos.mpr (hCne.image g)
        have hsplit : Used.card + Only.card = χ (Y ∪ C) := by
          have hle : Used.card ≤ Gcols.card := Finset.card_le_card hUsed_sub
          have honly : Only.card = Gcols.card - Used.card := Finset.card_sdiff_of_subset hUsed_sub
          have hgcols : Gcols.card = χ (Y ∪ C) := hgc
          omega
        have hOnly_le : Only.card ≤ (Finset.range (k - 1) \ C.image f).card := by
          rw [Finset.card_sdiff_of_subset hCf_sub, Finset.card_range, hCf_eq]
          omega
        obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hOnly_le
        let e := Finset.equivOfCardEq hT'card.symm
        obtain ⟨y₀, _⟩ := hYne
        let rep : ℕ → V := fun j => if hj : ∃ u ∈ C, g u = j then hj.choose else y₀
        have rep_spec {j : ℕ} (hj : j ∈ Used) : rep j ∈ C ∧ g (rep j) = j := by
          have hex : ∃ u ∈ C, g u = j := Finset.mem_image.mp hj
          simp only [rep, hex, ↓reduceDIte]
          exact hex.choose_spec
        let φ : ℕ → ℕ := fun j =>
          if hj : j ∈ Used then f (rep j)
          else if ho : j ∈ Only then (e ⟨j, ho⟩).val
          else 0
        have φ_used_mem {j : ℕ} (hj : j ∈ Used) : φ j ∈ C.image f := by
          simp only [φ, hj, ↓reduceDIte]
          exact Finset.mem_image_of_mem f (rep_spec hj).1
        have φ_only_mem {j : ℕ} (ho : j ∈ Only) : φ j ∈ Finset.range (k - 1) \ C.image f := by
          have hnot : j ∉ Used := (Finset.mem_sdiff.mp ho).2
          simp only [φ, hnot, ho, ↓reduceDIte]
          exact hT'sub (e ⟨j, ho⟩).property
        have φ_inj {j₁ j₂ : ℕ} (h1 : j₁ ∈ Gcols) (h2 : j₂ ∈ Gcols) (heq : φ j₁ = φ j₂) :
            j₁ = j₂ := by
          by_cases hu1 : j₁ ∈ Used <;> by_cases hu2 : j₂ ∈ Used
          · simp only [φ, hu1, hu2, ↓reduceDIte] at heq
            have hr1 := rep_spec hu1
            have hr2 := rep_spec hu2
            have hreq : rep j₁ = rep j₂ := hinj_f hr1.1 hr2.1 heq
            calc j₁ = g (rep j₁) := hr1.2.symm
              _ = g (rep j₂) := by rw [hreq]
              _ = j₂ := hr2.2
          · have ho2 : j₂ ∈ Only := Finset.mem_sdiff.mpr ⟨h2, hu2⟩
            exact ((Finset.mem_sdiff.mp (φ_only_mem ho2)).2 (heq ▸ φ_used_mem hu1)).elim
          · have ho1 : j₁ ∈ Only := Finset.mem_sdiff.mpr ⟨h1, hu1⟩
            exact ((Finset.mem_sdiff.mp (φ_only_mem ho1)).2 (heq.symm ▸ φ_used_mem hu2)).elim
          · have ho1 : j₁ ∈ Only := Finset.mem_sdiff.mpr ⟨h1, hu1⟩
            have ho2 : j₂ ∈ Only := Finset.mem_sdiff.mpr ⟨h2, hu2⟩
            have hsub : e ⟨j₁, ho1⟩ = e ⟨j₂, ho2⟩ := by
              apply Subtype.ext
              simpa [φ, hu1, hu2, ho1, ho2] using heq
            exact congrArg Subtype.val (e.injective hsub)
        let h : V → ℕ := fun x => if x ∈ Y then φ (g x) else f x
        have mem_XC {x : V} (hxW : x ∈ W) (hxY : x ∉ Y) : x ∈ X ∪ C := by
          have hx := hcover hxW
          simp only [Finset.mem_union] at hx ⊢
          tauto
        have hcross {p q : V} (hpY : p ∈ Y) (hqC : q ∈ C) (hadj : G.Adj p q) :
            φ (g p) ≠ f q := by
          intro heq
          have hgp : g p ∈ Gcols := Finset.mem_image_of_mem g (Finset.mem_union_left _ hpY)
          have hne : g p ≠ g q :=
            hg p (Finset.mem_union_left _ hpY) q (Finset.mem_union_right _ hqC) hadj
          by_cases hu : g p ∈ Used
          · simp only [φ, hu, ↓reduceDIte] at heq
            have hr := rep_spec hu
            have hreq : rep (g p) = q := hinj_f hr.1 hqC heq
            exact hne (by rw [← hr.2, hreq])
          · have ho : g p ∈ Only := Finset.mem_sdiff.mpr ⟨hgp, hu⟩
            exact (Finset.mem_sdiff.mp (φ_only_mem ho)).2 (heq ▸ Finset.mem_image_of_mem f hqC)
        have hprop : Proper W h := by
          intro p hp q hq hadj
          by_cases hpY : p ∈ Y <;> by_cases hqY : q ∈ Y
          · simp only [h, hpY, hqY, ↓reduceIte]
            intro heq
            have hgp : g p ∈ Gcols := Finset.mem_image_of_mem g (Finset.mem_union_left _ hpY)
            have hgq : g q ∈ Gcols := Finset.mem_image_of_mem g (Finset.mem_union_left _ hqY)
            exact hg p (Finset.mem_union_left _ hpY) q (Finset.mem_union_left _ hqY) hadj
              (φ_inj hgp hgq heq)
          · simp only [h, hpY, hqY, ↓reduceIte]
            rcases Finset.mem_union.mp (mem_XC hq hqY) with hqX | hqC
            · exact (hantiXY q hqX p hpY hadj.symm).elim
            · exact hcross hpY hqC hadj
          · simp only [h, hpY, hqY, ↓reduceIte]
            rcases Finset.mem_union.mp (mem_XC hp hpY) with hpX | hpC
            · exact (hantiXY p hpX q hqY hadj).elim
            · exact (hcross hqY hpC hadj.symm).symm
          · simpa [h, hpY, hqY] using hf p (mem_XC hp hpY) q (mem_XC hq hqY) hadj
        have himg : W.image h ⊆ Finset.range (k - 1) := by
          intro n hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
          by_cases hxY : x ∈ Y
          · simp only [h, hxY, ↓reduceIte]
            have hgx : g x ∈ Gcols := Finset.mem_image_of_mem g (Finset.mem_union_left _ hxY)
            by_cases hu : g x ∈ Used
            · exact hCf_sub (φ_used_mem hu)
            · exact (Finset.mem_sdiff.mp (φ_only_mem (Finset.mem_sdiff.mpr ⟨hgx, hu⟩))).1
          · simp only [h, hxY, ↓reduceIte]
            exact hfimg (Finset.mem_image_of_mem f (mem_XC hx hxY))
        exact contra_of_proper h hprop himg
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        have hspare : χ Y ≤ (Finset.range (k - 1) \ C.image f).card := by
          simp only [hCne, Finset.image_empty, Finset.sdiff_empty, Finset.card_range]
          exact hchiY
        exact no_spare hXCW hcover hantiXY f hf hfimg hspare
  have hWA : k + 1 ≤ χ (W \ A) + c := by
    rw [hBC_eq]
    exact key1 (by rw [← hAC_eq]; exact Finset.sdiff_subset) hBne hcoverAB hanti hchi_AC
      ((chi_mono Finset.subset_union_left).trans hchi_BC)
  have hWB : k + 1 ≤ χ (W \ B) + c := by
    rw [hAC_eq]
    exact key1 (by rw [← hBC_eq]; exact Finset.sdiff_subset) hAne hcoverBA hantiBA hchi_BC
      ((chi_mono Finset.subset_union_left).trans hchi_AC)
  have key2 : k + 1 ≤ χ A + c ∨ k + 1 ≤ χ B + c := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hA_le, hB_le⟩ := hboth
    have hc_eq : c = C.card := rfl
    rw [hc_eq] at hA_le hB_le
    obtain ⟨f₁, hf₁, hf₁img⟩ := exists_in_finset (A ∪ C) (Finset.range (k - 1))
      (by simpa [Finset.card_range] using hchi_AC)
    obtain ⟨f₂, hf₂, hf₂img⟩ := exists_in_finset (B ∪ C) (Finset.range (k - 1))
      (by simpa [Finset.card_range] using hchi_BC)
    have hS₁_sub : C.image f₁ ⊆ Finset.range (k - 1) :=
      (Finset.image_subset_image Finset.subset_union_right).trans hf₁img
    have hS₂_sub : C.image f₂ ⊆ Finset.range (k - 1) :=
      (Finset.image_subset_image Finset.subset_union_right).trans hf₂img
    by_cases hlt1 : (C.image f₁).card < C.card
    · have hspare : χ B ≤ (Finset.range (k - 1) \ C.image f₁).card := by
        rw [Finset.card_sdiff_of_subset hS₁_sub, Finset.card_range]
        omega
      exact no_spare (by rw [← hAC_eq]; exact Finset.sdiff_subset) hcoverAB hanti f₁ hf₁ hf₁img hspare
    by_cases hlt2 : (C.image f₂).card < C.card
    · have hspare : χ A ≤ (Finset.range (k - 1) \ C.image f₂).card := by
        rw [Finset.card_sdiff_of_subset hS₂_sub, Finset.card_range]
        omega
      exact no_spare (by rw [← hBC_eq]; exact Finset.sdiff_subset) hcoverBA hantiBA f₂ hf₂ hf₂img hspare
    have hc1 : (C.image f₁).card = C.card := le_antisymm Finset.card_image_le (Nat.le_of_not_lt hlt1)
    have hc2 : (C.image f₂).card = C.card := le_antisymm Finset.card_image_le (Nat.le_of_not_lt hlt2)
    have hinj1 : Set.InjOn f₁ (C : Set V) := Finset.injOn_of_card_image_eq hc1
    have hinj2 : Set.InjOn f₂ (C : Set V) := Finset.injOn_of_card_image_eq hc2
    let R : Finset ℕ := Finset.range (k - 1)
    let S₁ : Finset ℕ := C.image f₁
    let S₂ : Finset ℕ := C.image f₂
    have hcomp_eq : (R \ S₂).card = (R \ S₁).card := by
      rw [Finset.card_sdiff_of_subset hS₂_sub, Finset.card_sdiff_of_subset hS₁_sub, hc1, hc2]
    let e := Finset.equivOfCardEq hcomp_eq
    obtain ⟨a₀, _⟩ := hAne
    let rep₂ : ℕ → V := fun j => if hj : ∃ u ∈ C, f₂ u = j then hj.choose else a₀
    have rep₂_spec {j : ℕ} (hj : j ∈ S₂) : rep₂ j ∈ C ∧ f₂ (rep₂ j) = j := by
      have hex : ∃ u ∈ C, f₂ u = j := Finset.mem_image.mp hj
      simp only [rep₂, hex, ↓reduceDIte]
      exact hex.choose_spec
    let π : ℕ → ℕ := fun j =>
      if hj : j ∈ S₂ then f₁ (rep₂ j)
      else if ho : j ∈ R \ S₂ then (e ⟨j, ho⟩).val
      else 0
    have π_on_C {u : V} (hu : u ∈ C) : π (f₂ u) = f₁ u := by
      have hm : f₂ u ∈ S₂ := Finset.mem_image_of_mem f₂ hu
      simp only [π, hm, ↓reduceDIte]
      have hr := rep₂_spec hm
      rw [hinj2 hr.1 hu hr.2]
    have π_mem {j : ℕ} (hj : j ∈ R) : π j ∈ R := by
      by_cases hs : j ∈ S₂
      · simp only [π, hs, ↓reduceDIte]
        exact hS₁_sub (Finset.mem_image_of_mem f₁ (rep₂_spec hs).1)
      · have ho : j ∈ R \ S₂ := Finset.mem_sdiff.mpr ⟨hj, hs⟩
        simp only [π, hs, ho, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (e ⟨j, ho⟩).property).1
    have π_inj {j₁ j₂ : ℕ} (h1 : j₁ ∈ R) (h2 : j₂ ∈ R) (heq : π j₁ = π j₂) : j₁ = j₂ := by
      by_cases hs1 : j₁ ∈ S₂ <;> by_cases hs2 : j₂ ∈ S₂
      · simp only [π, hs1, hs2, ↓reduceDIte] at heq
        have hr1 := rep₂_spec hs1
        have hr2 := rep₂_spec hs2
        have hreq : rep₂ j₁ = rep₂ j₂ := hinj1 hr1.1 hr2.1 heq
        calc j₁ = f₂ (rep₂ j₁) := hr1.2.symm
          _ = f₂ (rep₂ j₂) := by rw [hreq]
          _ = j₂ := hr2.2
      · have ho2 : j₂ ∈ R \ S₂ := Finset.mem_sdiff.mpr ⟨h2, hs2⟩
        have hmem1 : π j₁ ∈ S₁ := by
          simp only [π, hs1, ↓reduceDIte]
          exact Finset.mem_image_of_mem f₁ (rep₂_spec hs1).1
        have hnot2 : π j₂ ∉ S₁ := by
          simp only [π, hs2, ho2, ↓reduceDIte]
          exact (Finset.mem_sdiff.mp (e ⟨j₂, ho2⟩).property).2
        exact (hnot2 (heq ▸ hmem1)).elim
      · have ho1 : j₁ ∈ R \ S₂ := Finset.mem_sdiff.mpr ⟨h1, hs1⟩
        have hmem2 : π j₂ ∈ S₁ := by
          simp only [π, hs2, ↓reduceDIte]
          exact Finset.mem_image_of_mem f₁ (rep₂_spec hs2).1
        have hnot1 : π j₁ ∉ S₁ := by
          simp only [π, hs1, ho1, ↓reduceDIte]
          exact (Finset.mem_sdiff.mp (e ⟨j₁, ho1⟩).property).2
        exact (hnot1 (heq.symm ▸ hmem2)).elim
      · have ho1 : j₁ ∈ R \ S₂ := Finset.mem_sdiff.mpr ⟨h1, hs1⟩
        have ho2 : j₂ ∈ R \ S₂ := Finset.mem_sdiff.mpr ⟨h2, hs2⟩
        have hsub : e ⟨j₁, ho1⟩ = e ⟨j₂, ho2⟩ := by
          apply Subtype.ext
          dsimp only [π] at heq
          rwa [dif_neg hs1, dif_pos ho1, dif_neg hs2, dif_pos ho2] at heq
        exact congrArg Subtype.val (e.injective hsub)
    let h : V → ℕ := fun x => if x ∈ B then π (f₂ x) else f₁ x
    have h_eq_BC {x : V} (hx : x ∈ B ∪ C) : h x = π (f₂ x) := by
      rcases Finset.mem_union.mp hx with hxB | hxC
      · simp [h, hxB]
      · have hxnotB : x ∉ B := (Finset.mem_sdiff.mp hxC).2 ∘ (fun hb => Finset.mem_union_right _ hb)
        simp [h, hxnotB, π_on_C hxC]
    have mem_AC {x : V} (hxW : x ∈ W) (hxB : x ∉ B) : x ∈ A ∪ C := by
      rw [← hAC_eq]
      exact Finset.mem_sdiff.mpr ⟨hxW, hxB⟩
    have hprop : Proper W h := by
      intro p hp q hq hadj
      by_cases hpB : p ∈ B <;> by_cases hqB : q ∈ B
      · rw [h_eq_BC (Finset.mem_union_left _ hpB), h_eq_BC (Finset.mem_union_left _ hqB)]
        intro heq
        exact hf₂ p (Finset.mem_union_left _ hpB) q (Finset.mem_union_left _ hqB) hadj
          (π_inj (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_left _ hpB)))
                 (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_left _ hqB))) heq)
      · rcases Finset.mem_union.mp (mem_AC hq hqB) with hqA | hqC
        · exact (hanti q hqA p hpB hadj.symm).elim
        · rw [h_eq_BC (Finset.mem_union_left _ hpB), h_eq_BC (Finset.mem_union_right _ hqC)]
          intro heq
          exact hf₂ p (Finset.mem_union_left _ hpB) q (Finset.mem_union_right _ hqC) hadj
            (π_inj (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_left _ hpB)))
                   (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_right _ hqC))) heq)
      · rcases Finset.mem_union.mp (mem_AC hp hpB) with hpA | hpC
        · exact (hanti p hpA q hqB hadj).elim
        · rw [h_eq_BC (Finset.mem_union_right _ hpC), h_eq_BC (Finset.mem_union_left _ hqB)]
          intro heq
          exact hf₂ p (Finset.mem_union_right _ hpC) q (Finset.mem_union_left _ hqB) hadj
            (π_inj (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_right _ hpC)))
                   (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_left _ hqB))) heq)
      · simpa [h, hpB, hqB] using hf₁ p (mem_AC hp hpB) q (mem_AC hq hqB) hadj
    have himg : W.image h ⊆ R := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      by_cases hxB : x ∈ B
      · simp only [h, hxB, ↓reduceIte]
        exact π_mem (hf₂img (Finset.mem_image_of_mem f₂ (Finset.mem_union_left _ hxB)))
      · simp only [h, hxB, ↓reduceIte]
        exact hf₁img (Finset.mem_image_of_mem f₁ (mem_AC hx hxB))
    exact contra_of_proper h hprop himg
  rcases key2 with hA | hB
  · exact Or.inl ⟨hA, hWA⟩
  · exact Or.inr ⟨hB, hWB⟩
