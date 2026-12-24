import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2

-- Step Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R2
-- Credit: @sturdy4days

/-!
# A single collision on a long block in a linear hypergraph

Use the inherited outside coloring and reserve the large block's own color
for a disjoint set of outside pairs. The remaining pair edges have lists of
size at least b or b - 1. We give the bipartite graph an auxiliary proper
coloring whose extreme color avoids one endpoint of each shorter list.
Galvin's kernel argument then colors all pairs from their lists.

The imported reductions supply the linearity lemma of @mucoucah and the
large-block and assembly lemmas of @animeinc and @sanchan. The stable matching lemma and the kernel
induction below are adapted from Section 3 of the following merged proof.
Source: https://github.com/lefttosolve2/open-math-agents/blob/2b440132cab2c1646861d0ec330840d50234bf0f/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-/

namespace SingleCollision
open Finset
open scoped Classical

/-- Gale-Shapley stable matching / kernel lemma: given a proper `D`-edge-coloring `c₀` of `E`,
every subset `F ⊆ E` contains a matching `K ⊆ F` dominating every `e ∈ F \ K` in the Galvin
orientation (`f.1 = e.1 ∧ c₀ f < c₀ e` or `f.2 = e.2 ∧ c₀ e < c₀ f`). -/
lemma gale_shapley_kernel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E F : Finset (α × β)} {D : ℕ} {c₀ : α × β → Fin D}
    (hFE : F ⊆ E)
    (hc₀ : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c₀ e₁ ≠ c₀ e₂) :
    ∃ K ⊆ F,
      (∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ e ∈ F, e ∉ K → ∃ f ∈ K, (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f)) ∧
      (F.Nonempty → K.Nonempty) := by
  let Kof : Finset (α × β) → Finset (α × β) := fun R =>
    R.filter (fun f => ∀ g ∈ R, g.1 = f.1 → c₀ f ≤ c₀ g)
  let Valid : Finset (α × β) → Prop := fun R =>
    R ⊆ F ∧ ∀ e ∈ F, e ∉ R → ∃ f ∈ Kof R, f.2 = e.2 ∧ c₀ e < c₀ f
  let Cands := F.powerset.filter Valid
  have hFvalid : F ∈ Cands := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, Subset.rfl, fun _ _ h => (h ‹_›).elim⟩
  obtain ⟨R, hRC, hRmin⟩ := exists_min_image Cands Finset.card ⟨F, hFvalid⟩
  have hRvalid : Valid R := (mem_filter.mp hRC).2
  have hRF : R ⊆ F := hRvalid.1
  have hRE : R ⊆ E := hRF.trans hFE
  set K := Kof R
  have hKR : K ⊆ R := filter_subset _ R
  have hKF : K ⊆ F := hKR.trans hRF
  -- Two distinct edges in K have distinct left endpoints (since c₀ is injective on left-incident edges!)
  have hK_L : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 := by
    intro e₁ h₁ e₂ h₂ hne hL
    have h₁' := mem_filter.mp h₁
    have h₂' := mem_filter.mp h₂
    have hle1 : c₀ e₁ ≤ c₀ e₂ := h₁'.2 e₂ h₂'.1 hL.symm
    have hle2 : c₀ e₂ ≤ c₀ e₁ := h₂'.2 e₁ h₁'.1 hL
    exact hc₀ e₁ (hRE h₁'.1) e₂ (hRE h₂'.1) hne (Or.inl hL) (le_antisymm hle1 hle2)
  -- Two distinct edges in K also have distinct right endpoints (else erasing the smaller one shrinks R!)
  have hK_R : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → e₁.2 ≠ e₂.2 := by
    intro e₁ h₁ e₂ h₂ hne hR_eq
    have h1R : e₁ ∈ R := hKR h₁
    have h2R : e₂ ∈ R := hKR h₂
    have hne_c : c₀ e₁ ≠ c₀ e₂ := hc₀ e₁ (hRE h1R) e₂ (hRE h2R) hne (Or.inr hR_eq)
    -- WLOG c₀ e₁ < c₀ e₂ (do symmetric helper)
    have hkill : ∀ u v : α × β, u ∈ K → v ∈ K → u ≠ v → u.2 = v.2 → c₀ u < c₀ v → False := by
      intro u v huK hvK huv hRuv hlt
      have huR : u ∈ R := hKR huK
      set R' := R.erase u
      have hK_keep : ∀ f ∈ K, f ≠ u → f ∈ Kof R' := by
        intro f hfK hfne
        have hf' := mem_filter.mp hfK
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hfne, hf'.1⟩,
          fun g hg hg1 => hf'.2 g (mem_of_mem_erase hg) hg1⟩
      have hvK' : v ∈ Kof R' := hK_keep v hvK huv.symm
      have hR'valid : Valid R' := by
        refine ⟨(erase_subset u R).trans hRF, fun e heF heR' => ?_⟩
        by_cases heu : e = u
        · subst heu; exact ⟨v, hvK', hRuv.symm, hlt⟩
        · have heR : e ∉ R := fun h => heR' (mem_erase.mpr ⟨heu, h⟩)
          obtain ⟨f, hfK, hf2, hfc⟩ := hRvalid.2 e heF heR
          by_cases hfu : f = u
          · subst hfu; exact ⟨v, hvK', hRuv.symm.trans hf2, hfc.trans hlt⟩
          · exact ⟨f, hK_keep f hfK hfu, hf2, hfc⟩
      have hR'C : R' ∈ Cands := mem_filter.mpr ⟨mem_powerset.mpr hR'valid.1, hR'valid⟩
      have hle := hRmin R' hR'C
      have hcard_lt : R'.card < R.card := card_erase_lt_of_mem huR
      omega
    rcases lt_or_gt_of_ne hne_c with hlt | hgt
    · exact hkill e₁ e₂ h₁ h₂ hne hR_eq hlt
    · exact hkill e₂ e₁ h₂ h₁ hne.symm hR_eq.symm hgt
  refine ⟨K, hKF, fun e₁ h₁ e₂ h₂ hne => ⟨hK_L e₁ h₁ e₂ h₂ hne, hK_R e₁ h₁ e₂ h₂ hne⟩, ?_, ?_⟩
  · -- Every e ∈ F \ K is dominated by some f ∈ K
    intro e heF heK
    by_cases heR : e ∈ R
    · -- Pick f ∈ R with f.1 = e.1 minimizing c₀ f
      set Ra := R.filter (fun g => g.1 = e.1)
      have hRa_ne : Ra.Nonempty := ⟨e, mem_filter.mpr ⟨heR, rfl⟩⟩
      obtain ⟨f, hfRa, hfmin⟩ := exists_min_image Ra (fun g => (c₀ g).val) hRa_ne
      rw [mem_filter] at hfRa
      have hfK : f ∈ K := mem_filter.mpr ⟨hfRa.1, fun g hg hg1 => by
        exact hfmin g (mem_filter.mpr ⟨hg, hg1.trans hfRa.2⟩)⟩
      have hfe : f ≠ e := fun h => heK (h ▸ hfK)
      have hle : c₀ f ≤ c₀ e := hfmin e (mem_filter.mpr ⟨heR, rfl⟩)
      have hne_c : c₀ f ≠ c₀ e := hc₀ f (hRE hfRa.1) e (hRE heR) hfe (Or.inl hfRa.2)
      exact ⟨f, hfK, Or.inl ⟨hfRa.2, lt_of_le_of_ne hle hne_c⟩⟩
    · obtain ⟨f, hfK, hf2, hfc⟩ := hRvalid.2 e heF heR
      exact ⟨f, hfK, Or.inr ⟨hf2, hfc⟩⟩
  · -- F.Nonempty → K.Nonempty
    intro ⟨e₀, he₀⟩
    by_cases heR : e₀ ∈ R
    · set Ra := R.filter (fun g => g.1 = e₀.1)
      obtain ⟨f, hfRa, hfmin⟩ := exists_min_image Ra (fun g => (c₀ g).val) ⟨e₀, mem_filter.mpr ⟨heR, rfl⟩⟩
      rw [mem_filter] at hfRa
      exact ⟨f, mem_filter.mpr ⟨hfRa.1, fun g hg hg1 => hfmin g (mem_filter.mpr ⟨hg, hg1.trans hfRa.2⟩)⟩⟩
    · obtain ⟨f, hfK, _, _⟩ := hRvalid.2 e₀ he₀ heR
      exact ⟨f, hfK⟩

/-- The edge list may lose a color if the orientation omits that rank. -/
theorem local_galvin {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Inhabited γ] {D : ℕ} (E : Finset (α × β)) (c₀ : α × β → Fin D)
    (hc₀ : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c₀ e₁ ≠ c₀ e₂)
    (Lists : α × β → Finset γ)
    (hLists : ∀ e ∈ E, D ≤ (Lists e).card ∨
      (D - 1 ≤ (Lists e).card ∧ ∃ r : Fin D, c₀ e ≠ r ∧
        ∀ f ∈ E, (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f) → c₀ f ≠ r)) :
    ∃ c : α × β → γ,
      (∀ e ∈ E, c e ∈ Lists e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
  -- Bondy-Boppana-Siegel kernel induction on cardinality of E' ⊆ E
  let outN : Finset (α × β) → α × β → Finset (α × β) := fun E' e =>
    E'.filter (fun f => (f.1 = e.1 ∧ c₀ f < c₀ e) ∨ (f.2 = e.2 ∧ c₀ e < c₀ f))
  have hmain : ∀ n : ℕ, ∀ E' ⊆ E, E'.card ≤ n →
      ∀ Ls : α × β → Finset γ, (∀ e ∈ E', (outN E' e).card + 1 ≤ (Ls e).card) →
      ∃ c : α × β → γ,
        (∀ e ∈ E', c e ∈ Ls e) ∧
        (∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → c e₁ ≠ c e₂) := by
    intro n
    induction n with
    | zero =>
      intro E' _ hcard _ _
      have hemp : E' = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨fun _ => default, fun _ h => (hemp ▸ h |> notMem_empty _).elim,
        fun _ h => (hemp ▸ h |> notMem_empty _).elim⟩
    | succ n ih =>
      intro E' hE'E hcard Ls hLs
      by_cases hemp : E' = ∅
      · exact ⟨fun _ => default, fun _ h => (hemp ▸ h |> notMem_empty _).elim,
          fun _ h => (hemp ▸ h |> notMem_empty _).elim⟩
      · obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hemp
        have hpos : 0 < (Ls e₀).card := by have := hLs e₀ he₀; omega
        obtain ⟨col, hcol⟩ := card_pos.mp hpos
        set F := E'.filter (fun e => col ∈ Ls e)
        have hFne : F.Nonempty := ⟨e₀, mem_filter.mpr ⟨he₀, hcol⟩⟩
        obtain ⟨K, hKF, hKmatch, hKdom, hKne⟩ :=
          gale_shapley_kernel ((filter_subset (fun e => col ∈ Ls e) E').trans hE'E) hc₀
        have hKE' : K ⊆ E' := hKF.trans (filter_subset _ E')
        set E'' := E' \ K
        have hE''card : E''.card ≤ n := by
          have hs : E''.card = E'.card - K.card := by rw [card_sdiff, inter_eq_left.mpr hKE']
          have hKpos : 1 ≤ K.card := card_pos.mpr (hKne hFne)
          have hKle : K.card ≤ E'.card := card_le_card hKE'
          omega
        let Ls' : α × β → Finset γ := fun e => (Ls e).erase col
        have hLs' : ∀ e ∈ E'', (outN E'' e).card + 1 ≤ (Ls' e).card := by
          intro e he''
          rw [mem_sdiff] at he''
          have hbase := hLs e he''.1
          by_cases hcol_e : col ∈ Ls e
          · have heF : e ∈ F := mem_filter.mpr ⟨he''.1, hcol_e⟩
            obtain ⟨f, hfK, hfdom⟩ := hKdom e heF he''.2
            have hf_in : f ∈ outN E' e := mem_filter.mpr ⟨hKE' hfK, hfdom⟩
            have hsub_out : outN E'' e ⊆ (outN E' e).erase f := by
              intro g hg
              rw [mem_filter, mem_sdiff] at hg
              exact mem_erase.mpr ⟨fun h => hg.1.2 (h ▸ hfK), mem_filter.mpr ⟨hg.1.1, hg.2⟩⟩
            have hout_le : (outN E'' e).card ≤ (outN E' e).card - 1 :=
              (card_le_card hsub_out).trans_eq (card_erase_of_mem hf_in)
            have hout_pos : 1 ≤ (outN E' e).card := card_pos.mpr ⟨f, hf_in⟩
            have hLcard : (Ls' e).card = (Ls e).card - 1 := card_erase_of_mem hcol_e
            omega
          · have hsub_out : outN E'' e ⊆ outN E' e :=
              filter_subset_filter _ sdiff_subset
            have hout_le := card_le_card hsub_out
            have hLcard : (Ls' e).card = (Ls e).card := by dsimp only [Ls']; rw [erase_eq_of_notMem hcol_e]
            omega
        obtain ⟨c', hc'mem, hc'prop⟩ := ih E'' (sdiff_subset.trans hE'E) hE''card Ls' hLs'
        refine ⟨fun e => if e ∈ K then col else c' e, ?_, ?_⟩
        · intro e he'
          dsimp only
          by_cases heK : e ∈ K
          · rw [if_pos heK]; exact (mem_filter.mp (hKF heK)).2
          · rw [if_neg heK]
            exact mem_of_mem_erase (hc'mem e (mem_sdiff.mpr ⟨he', heK⟩))
        · intro e₁ he₁ e₂ he₂ hne hshare
          dsimp only
          by_cases h1K : e₁ ∈ K <;> by_cases h2K : e₂ ∈ K
          · exfalso
            have hm := hKmatch e₁ h1K e₂ h2K hne
            rcases hshare with h | h <;> [exact hm.1 h; exact hm.2 h]
          · simp only [h1K, h2K, ↓reduceIte]
            intro heq
            have hmem : c' e₂ ∈ (Ls e₂).erase col := hc'mem e₂ (mem_sdiff.mpr ⟨he₂, h2K⟩)
            exact (notMem_erase col (Ls e₂)) (heq ▸ hmem)
          · simp only [h1K, h2K, ↓reduceIte]
            intro heq
            have hmem : c' e₁ ∈ (Ls e₁).erase col := hc'mem e₁ (mem_sdiff.mpr ⟨he₁, h1K⟩)
            exact (notMem_erase col (Ls e₁)) (heq.symm ▸ hmem)
          · simp only [h1K, h2K, ↓reduceIte]
            exact hc'prop e₁ (mem_sdiff.mpr ⟨he₁, h1K⟩) e₂ (mem_sdiff.mpr ⟨he₂, h2K⟩) hne hshare
  apply hmain E.card E Subset.rfl le_rfl Lists
  intro e he
  let S := insert e (outN E e)
  have hmem : e ∉ outN E e := by simp [outN]
  have hcard : S.card = (outN E e).card + 1 := card_insert_of_notMem hmem
  have hs : S ⊆ E := insert_subset he (filter_subset _ _)
  have hside (u) (hu : u ∈ S) :
      (u.1 = e.1 ∧ c₀ u ≤ c₀ e) ∨ (u.2 = e.2 ∧ c₀ e < c₀ u) := by
    rcases mem_insert.mp hu with rfl | h
    · exact Or.inl ⟨rfl, le_rfl⟩
    exact (mem_filter.mp h).2.imp_left fun p => ⟨p.1, p.2.le⟩
  have hi : Set.InjOn c₀ (S : Set (α × β)) := by
    intro u hu v hv h
    by_contra hne
    apply hc₀ u (hs hu) v (hs hv) hne _ h
    rcases hside u hu with h₁ | h₁ <;> rcases hside v hv with h₂ | h₂
    · exact Or.inl (h₁.1.trans h₂.1.symm)
    · exact (not_lt_of_ge h₁.2 (h.symm ▸ h₂.2)).elim
    · exact (not_lt_of_ge h₂.2 (h ▸ h₁.2)).elim
    · exact Or.inr (h₁.1.trans h₂.1.symm)
  rw [← hcard, ← card_image_of_injOn hi]
  rcases hLists e he with h | ⟨h,r,her,hr⟩
  · exact (card_le_univ _).trans (by simpa using h)
  refine (card_le_card (t := univ.erase r) ?_).trans (by simpa using h)
  intro i hi'
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hi'
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  rcases mem_insert.mp hf with rfl | h'
  · exact her
  exact hr f (mem_filter.mp h').1 (mem_filter.mp h').2

/-- Select one matching saturating both sets of full vertices. All its edges
meet the larger of the two designated sets on the same side. -/
lemma cover_full {α : Type*} [DecidableEq α]
    {X Y A B : Finset α} {E : Finset (α × α)}
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hAY : A.card ≤ Y.card) (hBX : B.card ≤ X.card)
    (hA : ∀ x ∈ A, ∀ y ∈ Y, (x,y) ∈ E)
    (hB : ∀ y ∈ B, ∀ x ∈ X, (x,y) ∈ E) :
    ∃ M ⊆ E,
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) ∧
      (∀ x ∈ A, ∃ e ∈ M, e.1 = x) ∧
      (∀ y ∈ B, ∃ e ∈ M, e.2 = y) ∧
      ((∀ e ∈ M, e.1 ∈ A) ∨ (∀ e ∈ M, e.2 ∈ B)) := by
  obtain ⟨V,hAV,hVX,hV⟩ := exists_subsuperset_card_eq hAX
    (le_max_left A.card B.card) (max_le (card_le_card hAX) hBX)
  obtain ⟨W,hBW,hWY,hW⟩ := exists_subsuperset_card_eq hBY
    (le_max_right A.card B.card) (max_le hAY (card_le_card hBY))
  have hs : V = A ∨ W = B := by
    rcases le_total B.card A.card with h | h
    · exact Or.inl (eq_of_subset_of_card_le hAV (by rw [hV, max_eq_left h])).symm
    · exact Or.inr (eq_of_subset_of_card_le hBW (by rw [hW, max_eq_right h])).symm
  let g : V ≃ W := Fintype.equivOfCardEq (by simp [hV, hW])
  let graph (x : V) := (x.val, (g x).val)
  let M := V.attach.image graph
  have hin (x : V) : graph x ∈ M := mem_image_of_mem _ (mem_attach V x)
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    rcases hs with h | h
    · exact hA _ (h ▸ x.property) _ (hWY (g x).property)
    · exact hB _ (h ▸ (g x).property) _ (hVX x.property)
  · intro e he f hf hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,rfl⟩ := mem_image.mp hf
    exact ⟨fun h => hne (congrArg graph (Subtype.ext h)),
      fun h => hne (congrArg graph (g.injective (Subtype.ext h)))⟩
  · intro x hx
    exact ⟨_,hin ⟨x,hAV hx⟩,rfl⟩
  · intro y hy
    let v : W := ⟨y,hBW hy⟩
    exact ⟨_,hin (g.symm v),congrArg Subtype.val (g.apply_symm_apply v)⟩
  · rcases hs with h | h
    · left
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact h ▸ x.property
    · right
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact h ▸ (g x).property

/-- Deleting the matching reduces the two degree bounds by one. -/
lemma after_cover {α : Type*} [DecidableEq α]
    {D : ℕ} {A : Finset α} {E M : Finset (α × α)}
    (p : α × α → α) (hME : M ⊆ E)
    (hdegree : ∀ x, (E.filter (fun e => p e = x)).card ≤ D)
    (hfull : ∀ x, (E.filter (fun e => p e = x)).card = D → x ∈ A)
    (hsat : ∀ x ∈ A, ∃ e ∈ M, p e = x) (x : α) :
    ((E \ M).filter (fun e => p e = x)).card ≤ D - 1 := by
  have hsub : ((E \ M).filter (fun e => p e = x)) ⊆ E.filter (fun e => p e = x) :=
    filter_subset_filter _ sdiff_subset
  rcases (hdegree x).eq_or_lt with h | h
  · obtain ⟨e,he,hx⟩ := hsat x (hfull x h)
    have hlt := card_lt_card (show ((E \ M).filter (fun f => p f = x)) ⊂
        E.filter (fun f => p f = x) from ⟨hsub,fun back =>
      (mem_sdiff.mp (mem_filter.mp (back (mem_filter.mpr ⟨hME he,hx⟩))).1).2 he⟩)
    omega
  · have := card_le_card hsub
    omega

/-- A complete row or column needs the larger list bound. Other edges
can lose one color, even when the maximum degree is attained. -/
theorem cross_lists {α γ : Type*} [DecidableEq α] [Fintype α] [DecidableEq γ] [Inhabited γ]
    {D : ℕ} (hD : 0 < D) {X Y A B : Finset α} {E : Finset (α × α)}
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hAY : A.card ≤ Y.card) (hBX : B.card ≤ X.card)
    (hA : ∀ x ∈ A, ∀ y ∈ Y, (x,y) ∈ E)
    (hB : ∀ y ∈ B, ∀ x ∈ X, (x,y) ∈ E)
    (hL : ∀ x, (E.filter (fun e => e.1 = x)).card ≤ D)
    (hR : ∀ y, (E.filter (fun e => e.2 = y)).card ≤ D)
    (hLf : ∀ x, (E.filter (fun e => e.1 = x)).card = D → x ∈ A)
    (hRf : ∀ y, (E.filter (fun e => e.2 = y)).card = D → y ∈ B)
    (Lists : α × α → Finset γ) (hmin : ∀ e ∈ E, D - 1 ≤ (Lists e).card)
    (hfull : ∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B → D ≤ (Lists e).card) :
    ∃ c : α × α → γ,
      (∀ e ∈ E, c e ∈ Lists e) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f) := by
  cases D with
  | zero => omega
  | succ d =>
    obtain ⟨M,hME,hmatch,hMA,hMB,hside⟩ := cover_full hAX hBY hAY hBX hA hB
    obtain ⟨c,hcL,hcR⟩ := E19LargeNAsymp.bipartite_edge_coloring (E \ M) d
      (after_cover Prod.fst hME hL hLf hMA) (after_cover Prod.snd hME hR hRf hMB)
    let r (e : α × α) : Fin (d+1) := if h : e ∈ E \ M then (c ⟨e,h⟩).succ else 0
    have hzero (e) (he : e ∈ E) (hr : r e = 0) : e ∈ M := by
      by_contra h
      exact Fin.succ_ne_zero _ ((dif_pos (mem_sdiff.mpr ⟨he,h⟩)).symm.trans hr)
    have hproper : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f := by
      intro e he f hf hne hshare h
      by_cases hem : e ∈ M
      · have hr : r e = 0 := dif_neg (fun hs => (mem_sdiff.mp hs).2 hem)
        have hm := hmatch e hem f (hzero f hf (h.symm.trans hr)) hne
        exact hshare.elim hm.1 hm.2
      have hes : e ∈ E \ M := mem_sdiff.mpr ⟨he,hem⟩
      have hfs : f ∈ E \ M := by
        refine mem_sdiff.mpr ⟨hf, fun hfm => hem (hzero e he (h.trans ?_))⟩
        exact dif_neg (fun hs => (mem_sdiff.mp hs).2 hfm)
      simp only [r, dif_pos hes, dif_pos hfs, Fin.succ_inj] at h
      have hne' : (⟨e,hes⟩ : ↥(E \ M)) ≠ ⟨f,hfs⟩ := fun ht => hne (congrArg Subtype.val ht)
      exact hshare.elim (fun hl => hcL _ _ hne' hl h) (fun hr => hcR _ _ hne' hr h)
    rcases hside with h | h
    · apply local_galvin E r hproper Lists
      intro e he
      by_cases ha : e.1 ∈ A
      · exact Or.inl (hfull e he (.inl ha))
      refine Or.inr ⟨hmin e he,0,fun hr => ha (h _ (hzero _ he hr)),?_⟩
      intro f hf hor hr
      rcases hor with ⟨heq,_⟩ | ⟨_,hlt⟩
      · exact ha (heq ▸ h _ (hzero _ hf hr))
      · exact (Fin.not_lt_zero _ (hr ▸ hlt))
    · have hp : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) →
          (r e).rev ≠ (r f).rev := by
        intro e he f hf hn hs ht
        exact hproper e he f hf hn hs (Fin.rev_inj.mp ht)
      apply local_galvin E (fun e => (r e).rev) hp Lists
      intro e he
      by_cases hb : e.2 ∈ B
      · exact Or.inl (hfull e he (.inr hb))
      refine Or.inr ⟨hmin e he,Fin.rev 0,fun hr => hb (h _ (hzero _ he (Fin.rev_inj.mp hr))),?_⟩
      intro f hf hor hr
      have hz := Fin.rev_inj.mp hr
      rcases hor with ⟨_,hlt⟩ | ⟨heq,_⟩
      · exact Fin.not_lt_zero _ (hz ▸ Fin.rev_lt_rev.mp hlt)
      · exact hb (heq ▸ h _ (hzero _ hf hz))

/-- Pair the marked points, using one unmarked point when their number is odd. -/
lemma pair_cover {α : Type*} [DecidableEq α] (W : Finset α) {z : α} (hz : z ∉ W) :
    ∃ I : Finset (Finset α),
      (∀ s ∈ I, ∃ x ∈ W, ∃ y ∈ insert z W, x ≠ y ∧ s = {x,y}) ∧
      (∀ s ∈ I, ∀ t ∈ I, s ≠ t → Disjoint s t) ∧
      (∀ x ∈ W, ∃ s ∈ I, x ∈ s) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : W.Nonempty
    · obtain ⟨x,hx⟩ := h
      by_cases hy : (W.erase x).Nonempty
      · obtain ⟨y,hy⟩ := hy
        have hyx := (mem_erase.mp hy).1
        have hyW := mem_of_mem_erase hy
        let R := (W.erase x).erase y
        have hRW : R ⊂ W := (erase_subset y _).trans_ssubset (erase_ssubset hx)
        obtain ⟨I,hform,hdis,hcov⟩ := ih R hRW (fun h => hz (hRW.1 h))
        have hxy (t) (ht : t ∈ I) : Disjoint ({x,y} : Finset α) t := by
          obtain ⟨v,hv,w,hw,_,rfl⟩ := hform t ht
          have hvx : v ≠ x := (mem_erase.mp (mem_of_mem_erase hv)).1
          have hvy : v ≠ y := (mem_erase.mp hv).1
          have hwx : w ≠ x := by
            rcases mem_insert.mp hw with rfl | hw'
            · exact fun heq => hz (heq ▸ hx)
            exact (mem_erase.mp (mem_of_mem_erase hw')).1
          have hwy : w ≠ y := by
            rcases mem_insert.mp hw with rfl | hw'
            · exact fun heq => hz (heq ▸ hyW)
            exact (mem_erase.mp hw').1
          simp [Finset.disjoint_left,hvx.symm,hvy.symm,hwx.symm,hwy.symm]
        refine ⟨insert {x,y} I, ?_, ?_, ?_⟩
        · intro s hs
          rcases mem_insert.mp hs with rfl | hs'
          · exact ⟨x,hx,y,mem_insert_of_mem hyW,hyx.symm,rfl⟩
          obtain ⟨v,hv,w,hw,hvw,rfl⟩ := hform s hs'
          exact ⟨v,hRW.1 hv,w,(insert_subset_insert z hRW.1) hw,hvw,rfl⟩
        · intro s hs t ht hne
          rcases mem_insert.mp hs with rfl | hs' <;> rcases mem_insert.mp ht with rfl | ht'
          · exact (hne rfl).elim
          · exact hxy t ht'
          · exact (hxy s hs').symm
          · exact hdis _ hs' _ ht' hne
        · intro v hv
          by_cases hvx : v = x
          · exact ⟨_,mem_insert_self _ _,by simp [hvx]⟩
          by_cases hvy : v = y
          · exact ⟨_,mem_insert_self _ _,by simp [hvy]⟩
          obtain ⟨t,ht,hvt⟩ := hcov v (mem_erase.mpr ⟨hvy,mem_erase.mpr ⟨hvx,hv⟩⟩)
          exact ⟨t,mem_insert_of_mem ht,hvt⟩
      · have heq : W = {x} := by
          ext y
          simp only [mem_singleton]
          exact ⟨fun h => by
            by_contra hne
            exact hy ⟨y,mem_erase.mpr ⟨hne,h⟩⟩,fun he => he.symm ▸ hx⟩
        have hxz : x ≠ z := fun h => hz (h ▸ hx)
        refine ⟨{{x,z}},?_,?_,?_⟩ <;> simp [heq,hxz]
    · exact ⟨∅,by simp,by simp,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- Counting the other lines through an outside point bounds its outside
degree. At equality every incident line has exactly two outside points. -/
lemma outside_bound {n : ℕ} {K : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hlin : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → (a ∩ c).card ≤ 1) :
    let U := univ \ b
    let F := (K.erase b).filter (fun s => 2 ≤ (s ∩ U).card)
    ∀ y ∈ U, (F.filter (fun e => y ∈ e)).card ≤ U.card - 1 ∧
      ((F.filter (fun e => y ∈ e)).card = U.card - 1 →
        ∀ s ∈ F, y ∈ s → (s ∩ U).card ≤ 2) := by
  intro U F y hy
  have hFK : F ⊆ K := (filter_subset _ _).trans (erase_subset _ _)
  have hs (s) (hs : s ∈ F) (hys : y ∈ s) :
      (F.filter (fun e => y ∈ e)).card + (s ∩ U).card ≤ U.card + 1 := by
    have h := E19LargeNChangLawler.deg_at_u_outside_block_le K b hlin hFK (hFK hs)
      (s := 2) le_rfl (fun _ he => (mem_filter.mp he).2) (mem_inter.mpr ⟨hys,hy⟩)
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hs,hys⟩),
      show 2 - 1 = (1 : ℕ) by decide,Nat.div_one] at h
    have hle : (s ∩ U).card ≤ U.card := card_le_card inter_subset_right
    change (F.filter (fun e => y ∈ e)).card - 1 ≤ U.card - (s ∩ U).card at h
    omega
  constructor
  · by_cases h : (F.filter (fun e => y ∈ e)).Nonempty
    · obtain ⟨s,hs'⟩ := h
      obtain ⟨hsF,hys⟩ := mem_filter.mp hs'
      have h2 : 2 ≤ (s ∩ U).card := (mem_filter.mp hsF).2
      have := hs s hsF hys
      omega
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _
  · intro h s hsF hys
    have := hs s hsF hys
    omega

/-- At a full column no outside block can also use a row point. -/
lemma no_cross {n : ℕ} {K : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hlin : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → (a ∩ c).card ≤ 1)
    {s : Finset (Fin n)} (hs : s ∈ (K.erase b).filter (fun a => 2 ≤ (a ∩ (univ \ b)).card))
    {x y : Fin n} (hx : x ∈ b) (hy : y ∈ univ \ b)
    (hxy : ({x,y} : Finset (Fin n)) ∈ K) (hxs : x ∈ s) (hys : y ∈ s) : False := by
  have hneq : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
  have hne : s ≠ {x,y} := by
    intro h
    have hle : (s ∩ (univ \ b)).card ≤ 1 := by
      refine (card_le_card (t := {y}) ?_).trans (by simp)
      intro z hz
      obtain ⟨hzs,hzu⟩ := mem_inter.mp hz
      rw [h] at hzs
      rcases mem_insert.mp hzs with rfl | hzy
      · exact ((mem_sdiff.mp hzu).2 hx).elim
      exact hzy
    exact (by have := (mem_filter.mp hs).2; omega)
  exact hneq (card_le_one.mp (hlin _ (mem_of_mem_erase (mem_filter.mp hs).1) _ hxy hne)
    _ (mem_inter.mpr ⟨hxs,by simp⟩) _ (mem_inter.mpr ⟨hys,by simp⟩))

/-- Reserve the long block's own color for pair blocks meeting all full
columns of largest possible outside degree. -/
lemma reserve {n : ℕ} {K : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hlin : ∀ a ∈ K, ∀ c ∈ K, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) :
    let U := univ \ b
    let F := (K.erase b).filter (fun s => 2 ≤ (s ∩ U).card)
    let B := U.filter (fun y => ∀ x ∈ b, ({x,y} : Finset (Fin n)) ∈ K)
    (∃ s ∈ F, (s ∩ b).Nonempty) →
    ∃ I ⊆ F, (∀ s ∈ I, Disjoint s b) ∧
      (∀ s ∈ I, ∀ t ∈ I, s ≠ t → Disjoint s t) ∧
      (∀ y ∈ B, ((F \ I).filter (fun s => y ∈ s)).card ≤ U.card - 2) := by
  intro U F B hm
  let W := B.filter (fun y => (F.filter (fun s => y ∈ s)).card = U.card - 1)
  have hWU : W ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  have hmiss (s) (hs : s ∈ F) (y) (hy : y ∈ B) (hys : y ∈ s) : Disjoint s b := by
    refine disjoint_left.mpr fun x hxs hx => ?_
    exact no_cross hlin hs hx (mem_filter.mp hy).1 ((mem_filter.mp hy).2 x hx) hxs hys
  obtain ⟨s,hs,x,hx⟩ := hm
  have h2 : 2 ≤ (s ∩ U).card := (mem_filter.mp hs).2
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (s ∩ U).card by omega)
  have hzW : z ∉ W := by
    intro h
    exact disjoint_left.mp (hmiss s hs z (mem_filter.mp h).1 (mem_inter.mp hz).1)
      (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hpair (y) (hy : y ∈ W) (v) (hv : v ∈ U) (hne : y ≠ v) :
      ({y,v} : Finset (Fin n)) ∈ F := by
    obtain ⟨t,⟨ht,hyt,hvt⟩,_⟩ := hcov y v hne
    have hyU := hWU hy
    have hnt : t ≠ b := fun h => (mem_sdiff.mp hyU).2 (h ▸ hyt)
    have hsub : ({y,v} : Finset (Fin n)) ⊆ t ∩ U := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_inter.mpr ⟨hyt,hyU⟩
      have he := mem_singleton.mp hw
      exact he.symm ▸ mem_inter.mpr ⟨hvt,hv⟩
    have hcard : ({y,v} : Finset (Fin n)).card = 2 := by simp [hne]
    have htF : t ∈ F := mem_filter.mpr ⟨mem_erase.mpr ⟨hnt,ht⟩,
      hcard ▸ card_le_card hsub⟩
    have hle := (outside_bound (b := b) hlin y hyU).2 (mem_filter.mp hy).2 t htF hyt
    have htu : t ⊆ U := fun w hw => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp (hmiss t htF y (mem_filter.mp hy).1 hyt) hw⟩
    rw [inter_eq_left.mpr htu] at hsub hle
    have ht' : ({y,v} : Finset (Fin n)) = t :=
      eq_of_subset_of_card_le hsub (hle.trans_eq hcard.symm)
    exact ht'.symm ▸ htF
  obtain ⟨I,hform,hdis,hcover⟩ := pair_cover W hzW
  have hIF : I ⊆ F := by
    intro t ht
    obtain ⟨y,hy,v,hv,hne,rfl⟩ := hform t ht
    exact hpair y hy v ((insert_subset (mem_inter.mp hz).2 hWU) hv) hne
  refine ⟨I,hIF,?_,hdis,?_⟩
  · intro t ht
    obtain ⟨y,hy,v,_,_,h⟩ := hform t ht
    exact hmiss t (hIF ht) y (mem_filter.mp hy).1 (by simp [h])
  · intro y hy
    have hle := (outside_bound (b := b) hlin y (mem_filter.mp hy).1).1
    change (F.filter (fun s => y ∈ s)).card ≤ U.card - 1 at hle
    have hsub : (F \ I).filter (fun s => y ∈ s) ⊆ F.filter (fun s => y ∈ s) :=
      filter_subset_filter _ sdiff_subset
    rcases hle.eq_or_lt with h | h
    · obtain ⟨t,ht,hyt⟩ := hcover y (mem_filter.mpr ⟨hy,h⟩)
      have := card_lt_card (show (F \ I).filter (fun s => y ∈ s) ⊂ F.filter (fun s => y ∈ s)
        from ⟨hsub,fun hback =>
          (mem_sdiff.mp (mem_filter.mp (hback (mem_filter.mpr ⟨hIF ht,hyt⟩))).1).2 ht⟩)
      omega
    · have := card_le_card hsub
      omega

/-- Apply the short-list theorem to a subset of a rectangular board. -/
theorem rectangle {α γ : Type*} [DecidableEq α] [Fintype α] [DecidableEq γ] [Inhabited γ]
    {X Y : Finset α} {E : Finset (α × α)} (hXY : Y.card ≤ X.card)
    (hY : 0 < Y.card) (hE : E ⊆ X ×ˢ Y) (L : α × α → Finset γ)
    (hmin : ∀ e ∈ E, X.card - 1 ≤ (L e).card)
    (hrow : ∀ e ∈ E, (∀ y ∈ Y, (e.1,y) ∈ E) → X.card ≤ (L e).card)
    (hcol : ∀ e ∈ E, (∀ x ∈ X, (x,e.2) ∈ E) → X.card ≤ (L e).card) :
    ∃ c : α × α → γ,
      (∀ e ∈ E, c e ∈ L e) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f) := by
  let A := X.filter fun x => X.card = Y.card ∧ ∀ y ∈ Y, (x,y) ∈ E
  let B := Y.filter fun y => ∀ x ∈ X, (x,y) ∈ E
  have hAX : A ⊆ X := filter_subset _ _
  have hBY : B ⊆ Y := filter_subset _ _
  have hAY : A.card ≤ Y.card := by
    by_cases h : X.card = Y.card
    · exact (card_le_card hAX).trans_eq h
    have ha : A = ∅ := by simp [A,h]
    simp [ha]
  have hL (x : α) : E.filter (fun e => e.1 = x) ⊆ ({x} : Finset α) ×ˢ Y := by
    intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨mem_singleton.mpr hx,(mem_product.mp (hE he)).2⟩
  have hR (y : α) : E.filter (fun e => e.2 = y) ⊆ X ×ˢ ({y} : Finset α) := by
    intro e he
    obtain ⟨he,hy⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨(mem_product.mp (hE he)).1,mem_singleton.mpr hy⟩
  have hLe (x : α) : (E.filter (fun e => e.1 = x)).card ≤ Y.card := by
    simpa using card_le_card (hL x)
  have hRe (y : α) : (E.filter (fun e => e.2 = y)).card ≤ X.card := by
    simpa using card_le_card (hR y)
  refine cross_lists (hY.trans_le hXY) hAX hBY hAY ((card_le_card hBY).trans hXY)
    (fun _ hx => (mem_filter.mp hx).2.2) (fun _ hy => (mem_filter.mp hy).2)
    (fun x => (hLe x).trans hXY) hRe ?_ ?_ L hmin ?_
  · intro x hx
    have h : X.card = Y.card := le_antisymm (hx ▸ hLe x) hXY
    have heq := eq_of_subset_of_card_le (hL x) (by simp [hx,h])
    have hall (y) (hy : y ∈ Y) : (x,y) ∈ E := by
      have hf : (x,y) ∈ E.filter (fun e => e.1 = x) := by rw [heq];simp [hy]
      exact (mem_filter.mp hf).1
    obtain ⟨y,hy⟩ := card_pos.mp hY
    exact mem_filter.mpr ⟨(mem_product.mp (hE (hall _ hy))).1,h,hall⟩
  · intro y hy
    have heq := eq_of_subset_of_card_le (hR y) (by simp [hy])
    have hall (x) (hx : x ∈ X) : (x,y) ∈ E := by
      have hf : (x,y) ∈ E.filter (fun e => e.2 = y) := by rw [heq];simp [hx]
      exact (mem_filter.mp hf).1
    obtain ⟨x,hx⟩ := card_pos.mp (hY.trans_le hXY)
    exact mem_filter.mpr ⟨(mem_product.mp (hE (hall _ hx))).2,hall⟩
  · intro e he h
    rcases h with h | h
    · exact hrow e he (mem_filter.mp h).2.2
    exact hcol e he (mem_filter.mp h).2

/-- The available colors at a pair are the complement of the colors
already used at either point. -/
theorem assign_pairs {n k : ℕ} [NeZero k]
    {X Y : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hXY : Y.card ≤ X.card) (hY : 2 ≤ Y.card) (hE : E ⊆ X ×ˢ Y)
    (hk : X.card + Y.card = k + 1)
    {F : Finset (Finset (Fin n))} (cU : F → Fin k)
    (hXdeg : ∀ x ∈ X, (F.filter (fun s => x ∈ s)).card ≤ 1)
    (hYdeg : ∀ y ∈ Y, (F.filter (fun s => y ∈ s)).card ≤ Y.card - 1)
    (hXfull : ∀ x ∈ X, (∀ y ∈ Y, (x,y) ∈ E) →
      (F.filter (fun s => x ∈ s)).card = 0)
    (hYfull : ∀ y ∈ Y, (∀ x ∈ X, (x,y) ∈ E) →
      (F.filter (fun s => y ∈ s)).card ≤ Y.card - 2) :
    ∃ c : Fin n × Fin n → Fin k,
      (∀ e ∈ E, ∀ s : F, cU s = c e → e.1 ∉ s.val ∧ e.2 ∉ s.val) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f) := by
  let used (x : Fin n) := (F.attach.filter (fun s => x ∈ s.val)).image cU
  have hbound (x : Fin n) : (used x).card ≤ (F.filter (fun s => x ∈ s)).card := by
    refine card_image_le.trans ?_
    rw [filter_attach (fun s => x ∈ s),card_map,card_attach]
  let L (e : Fin n × Fin n) := univ \ (used e.1 ∪ used e.2)
  have hsum (e) : k ≤ (L e).card + (F.filter (fun s => e.1 ∈ s)).card +
      (F.filter (fun s => e.2 ∈ s)).card := by
    have h : k ≤ (L e).card + (used e.1 ∪ used e.2).card := by
      simpa [L] using (card_le_card_sdiff_add_card (s := (univ : Finset (Fin k)))
        (t := used e.1 ∪ used e.2))
    have h' := (card_union_le (used e.1) (used e.2)).trans
      (Nat.add_le_add (hbound e.1) (hbound e.2))
    omega
  have hmin : ∀ e ∈ E, X.card - 1 ≤ (L e).card := by
    intro e he
    obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
    have := hsum e
    have := hXdeg e.1 hx
    have := hYdeg e.2 hy
    omega
  have hrow : ∀ e ∈ E, (∀ y ∈ Y, (e.1,y) ∈ E) → X.card ≤ (L e).card := by
    intro e he h
    obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
    have := hsum e
    have := hXfull e.1 hx h
    have := hYdeg e.2 hy
    omega
  have hcol : ∀ e ∈ E, (∀ x ∈ X, (x,e.2) ∈ E) → X.card ≤ (L e).card := by
    intro e he h
    obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
    have := hsum e
    have := hXdeg e.1 hx
    have := hYfull e.2 hy h
    omega
  obtain ⟨c,hc,hprop⟩ := rectangle hXY (by omega) hE L hmin hrow hcol
  refine ⟨c,?_,hprop⟩
  intro e he s hs
  have hfree := (mem_sdiff.mp (hc e he)).2
  have hm (x) (hx : x ∈ s.val) : c e ∈ used x :=
    mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_attach F s,hx⟩,hs⟩
  exact ⟨fun h => hfree (mem_union_left _ (hm _ h)),
    fun h => hfree (mem_union_right _ (hm _ h))⟩

end SingleCollision

open Finset SingleCollision
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R2.H1 := by
  refine Filter.Eventually.of_forall ?_
  intro n K hsize hcov hex S hSK _ _
  obtain ⟨b,hb,hlarge,hgap,hdb,hmix,_⟩ := hex
  have hn : 1 < n := by omega
  have hlin : ∀ a ∈ K, ∀ d ∈ K, a ≠ d → (a ∩ d).card ≤ 1 :=
    fun _ ha _ hd hne => OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.inter_card_le_one
      K hcov ha hd hne
  apply E19LargeNR1.color_core_of_full (by omega) hSK
  let U := univ \ b
  let F := (K.erase b).filter (fun s => 2 ≤ (s ∩ U).card)
  let E := (b ×ˢ U).filter (fun e => ({e.1,e.2} : Finset (Fin n)) ∈ K)
  have hu : U.card = n - b.card := by
    rw [show U = univ \ b from rfl,card_sdiff_of_subset (subset_univ b)]
    simp
  have hsum : b.card + U.card = n - 1 + 1 := by
    have hle : b.card ≤ n := by simpa using card_le_univ b
    omega
  have hU : 2 ≤ U.card := by omega
  have hub : U.card ≤ b.card := by omega
  have hU' : (univ \ b).card = n - b.card := hu
  let _ : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨I,hIF,hIb,hdis,hfull⟩ := reserve (b := b) hlin hcov hmix
  obtain ⟨cF,hcF⟩ := E19LargeNChangLawler.color_LU_chang_lawler (db := 0)
    (q := n - 1) K b hb hlin hdb hU (by omega) (by omega)
  let J := F \ I
  let liftJ (s : J) : F := ⟨s.val,(mem_sdiff.mp s.property).1⟩
  let cU (s : J) := cF (liftJ s)
  have hcU : ∀ s t : J, s ≠ t → (s.val ∩ t.val).Nonempty → cU s ≠ cU t := by
    intro s t hne h
    exact hcF (liftJ s) (liftJ t) (fun he => hne (Subtype.ext (congrArg (fun g : F => g.val) he))) h
  have hJG (x : Fin n) :
      (J.filter (fun s => x ∈ s)).card ≤ (F.filter (fun s => x ∈ s)).card :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hrow (x) (hx : x ∈ b) (h : ∀ y ∈ U, (x,y) ∈ E) :
      (J.filter (fun s => x ∈ s)).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨hsJ,hxs⟩ := mem_filter.mp hs
    have hsF : s ∈ F := (mem_sdiff.mp hsJ).1
    have h2 : 2 ≤ (s ∩ U).card := (mem_filter.mp hsF).2
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s ∩ U).card by omega)
    obtain ⟨hys,hyU⟩ := mem_inter.mp hy
    exact no_cross hlin hsF hx hyU (mem_filter.mp (h y hyU)).2 hxs hys
  have hcol (y) (hy : y ∈ U) (h : ∀ x ∈ b, (x,y) ∈ E) :
      (J.filter (fun s => y ∈ s)).card ≤ U.card - 2 :=
    hfull y (mem_filter.mpr ⟨hy,fun x hx => (mem_filter.mp (h x hx)).2⟩)
  obtain ⟨c,havoid,hcolor⟩ := assign_pairs (E := E) hub hU (filter_subset _ _) hsum cU
    (fun x hx => (hJG x).trans (hdb x hx))
    (fun y hy => (hJG y).trans (outside_bound (b := b) hlin y hy).1) hrow hcol
  let M (i : Fin (n - 1)) := E.filter (fun e => c e = i)
  have hrest : E \ univ.biUnion M = ∅ := by
    rw [sdiff_eq_empty_iff_subset]
    intro e he
    exact mem_biUnion.mpr ⟨c e,mem_univ _,mem_filter.mpr ⟨he,rfl⟩⟩
  refine E19LargeNDeWerra.assemble_b_coloring K b hb hsize hlin I hIF hIb hdis cU hcU
    (by omega) M (fun _ => filter_subset _ _) ?_ ?_ ?_ ?_ ?_
  · intro i e he f hf hne
    obtain ⟨he,hce⟩ := mem_filter.mp he
    obtain ⟨hf,hcf⟩ := mem_filter.mp hf
    have hno (hs : e.1 = f.1 ∨ e.2 = f.2) := hcolor e he f hf hne hs (hce.trans hcf.symm)
    exact ⟨fun h => hno (.inl h),fun h => hno (.inr h)⟩
  · intro i e he
    obtain ⟨he,hce⟩ := mem_filter.mp he
    constructor
    · intro h
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      exact (havoid e he v ((mem_filter.mp hv).2.trans hce.symm)).1 (mem_inter.mp hx).1
    · intro h
      obtain ⟨s,hs,hy⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      exact (havoid e he v ((mem_filter.mp hv).2.trans hce.symm)).2 (mem_inter.mp hy).1
  · intro i j hne
    exact disjoint_left.mpr fun e hi hj =>
      hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro x
    change ((E \ univ.biUnion M).filter (fun e => e.1 = x)).card ≤ _
    rw [hrest,filter_empty,card_empty]
    exact Nat.zero_le _
  · intro y
    change ((E \ univ.biUnion M).filter (fun e => e.2 = y)).card ≤ _
    rw [hrest,filter_empty,card_empty]
    exact Nat.zero_le _
