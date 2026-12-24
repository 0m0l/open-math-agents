-- Credit: @longvvy
import OMAReductions.R_Erdos628_erdos_628_R3

/-! Proof of `Erdos628.erdos_628.R3.H1`: chromatic-rank compression of nonclique proper modules. -/

theorem OMA.solution : OMA.R_Erdos628_erdos_628_R3.H1 := by
  intro V _ _ G W M χ hcrit hnojoin hclique hMW hmod hnotcl
  classical
  have hχ_min := fun S => OMA.R_Erdos628_erdos_628_R3.color_minimum G S
  have hχ_le {S : Finset V} {c : V → ℕ}
      (hc : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) : χ S ≤ (S.image c).card :=
    (hχ_min S).2 ⟨c, hc, rfl⟩
  have hχ_mono {S T : Finset V} (hST : S ⊆ T) : χ S ≤ χ T := by
    obtain ⟨c, hc, hcard⟩ := (hχ_min T).1
    exact (hχ_le fun p hp q hq => hc p (hST hp) q (hST hq)).trans
      ((Finset.card_le_card (Finset.image_subset_image hST)).trans_eq hcard)
  -- Since M is not a clique, pick two distinct non-adjacent vertices x₀, y₀ ∈ M.
  have hpair : ∃ x₀ ∈ M, ∃ y₀ ∈ M, x₀ ≠ y₀ ∧ ¬ G.Adj x₀ y₀ := by
    by_contra h
    push Not at h
    exact hnotcl fun x hx y hy hxy => h x hx y hy hxy
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hnadj₀⟩ := hpair
  have hM_ne : M.Nonempty := ⟨x₀, hx₀⟩
  -- Hence χ M < M.card.
  have hχM_lt : χ M < M.card := by
    let idx : V → ℕ := fun v => (Fintype.equivFin V v).val
    have hidx_inj : Function.Injective idx := fun _ _ h =>
      (Fintype.equivFin V).injective (Fin.ext h)
    let c0 : V → ℕ := fun v => if v = y₀ then idx x₀ else idx v
    have hc0 : ∀ p ∈ M, ∀ q ∈ M, G.Adj p q → c0 p ≠ c0 q := by
      intro p _ q _ hpq heq
      have hne := G.ne_of_adj hpq
      by_cases hp : p = y₀ <;> by_cases hq : q = y₀
      · exact hne (hp.trans hq.symm)
      · simp only [c0, hp, hq, ↓reduceIte] at heq
        have := hidx_inj heq
        subst hp; subst this
        exact hnadj₀ hpq.symm
      · simp only [c0, hp, hq, ↓reduceIte] at heq
        have := hidx_inj heq
        subst hq; subst this
        exact hnadj₀ hpq
      · simp only [c0, hp, hq, ↓reduceIte] at heq
        exact hne (hidx_inj heq)
    have hsub : M.image c0 ⊆ (M.erase y₀).image idx := by
      intro n hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
      by_cases hvy : v = y₀
      · simp only [c0, hvy, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨x₀, Finset.mem_erase.mpr ⟨hxy₀, hx₀⟩, rfl⟩
      · simp only [c0, hvy, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvy, hv⟩, rfl⟩
    calc χ M ≤ (M.image c0).card := hχ_le hc0
      _ ≤ ((M.erase y₀).image idx).card := Finset.card_le_card hsub
      _ ≤ (M.erase y₀).card := Finset.card_image_le
      _ < M.card := Finset.card_erase_lt_of_mem hy₀
  -- Take an optimal proper coloring c of G on M and pick one representative per color.
  obtain ⟨c, hc_prop, hc_card⟩ := (hχ_min M).1
  let rep : ℕ → V := fun col => if h : ∃ x ∈ M, c x = col then h.choose else x₀
  have hrep_mem {col : ℕ} (hcol : col ∈ M.image c) : rep col ∈ M := by
    have h : ∃ x ∈ M, c x = col := Finset.mem_image.mp hcol
    simpa [rep, h] using h.choose_spec.1
  have hrep_c {col : ℕ} (hcol : col ∈ M.image c) : c (rep col) = col := by
    have h : ∃ x ∈ M, c x = col := Finset.mem_image.mp hcol
    simpa [rep, h] using h.choose_spec.2
  have hrep_inj : Set.InjOn rep (M.image c : Set ℕ) := by
    intro a ha b hb hab
    rw [← hrep_c ha, ← hrep_c hb, hab]
  let K : Finset V := (M.image c).image rep
  have hK_sub_M : K ⊆ M := by
    intro u hu
    obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.mp hu
    exact hrep_mem hcol
  have hK_card : K.card = χ M := by
    rw [Finset.card_image_of_injOn hrep_inj, hc_card]
  have hK_ssub_M : K ⊂ M :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub_M, fun h => by
      have := congrArg Finset.card h
      omega⟩
  -- Define U, f, and J.
  let U : Finset V := (W \ M) ∪ K
  have hU_ssub_W : U ⊂ W := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · exact Finset.union_subset Finset.sdiff_subset (hK_sub_M.trans hMW.subset)
    · intro hUW
      obtain ⟨y, hyM, hyK⟩ := Finset.exists_of_ssubset hK_ssub_M
      have hyU : y ∈ U := hUW ▸ hMW.subset hyM
      rcases Finset.mem_union.mp hyU with hy | hy
      · exact (Finset.mem_sdiff.mp hy).2 hyM
      · exact hyK hy
  let f : V → V := fun x => if x ∈ M then rep (c x) else x
  have hf_mem_K {x : V} (hx : x ∈ M) : f x ∈ K := by
    simp only [f, hx, ↓reduceIte]
    exact Finset.mem_image_of_mem rep (Finset.mem_image_of_mem c hx)
  have hf_c {x : V} (hx : x ∈ M) : c (f x) = c x := by
    simp only [f, hx, ↓reduceIte]
    exact hrep_c (Finset.mem_image_of_mem c hx)
  have hf_out {x : V} (hx : x ∉ M) : f x = x := by
    simp [f, hx]
  have hf_fix_K {u : V} (hu : u ∈ K) : f u = u := by
    obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.mp hu
    simp only [f, hrep_mem hcol, ↓reduceIte, hrep_c hcol]
  have hmaps : Set.MapsTo f (W : Set V) (U : Set V) := by
    intro x hx
    change f x ∈ U
    by_cases hxM : x ∈ M
    · exact Finset.mem_union_right _ (hf_mem_K hxM)
    · rw [hf_out hxM]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
  let J : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ ((u ∈ K ∧ v ∈ K) ∨ G.Adj u v)
    symm := { symm := fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)
      (fun hg => Or.inr hg.symm)⟩ }
    loopless := { irrefl := fun _ ⟨hne, _⟩ => hne rfl }
  }
  have hmod_adj {v x y : V} (hv : v ∈ W \ M) (hx : x ∈ M) (hy : y ∈ M) (hvx : G.Adj v x) :
      G.Adj v y := by
    rcases hmod v hv with hall | hnone
    · exact hall y hy
    · exact absurd hvx (hnone x hx)
  refine ⟨J, U, f, ?_⟩
  let ρ : Finset V → ℕ := fun S => (J.induce (S : Set V)).chromaticNumber.toNat
  have hρ_min := fun S => OMA.R_Erdos628_erdos_628_R3.color_minimum J S
  have hρ_le {S : Finset V} {g : V → ℕ}
      (hg : ∀ p ∈ S, ∀ q ∈ S, J.Adj p q → g p ≠ g q) : ρ S ≤ (S.image g).card :=
    (hρ_min S).2 ⟨g, hg, rfl⟩
  -- Core fiber rank-preservation lemma.
  have hfiber : ∀ T ⊆ U, ρ T = χ (W.filter fun x => f x ∈ T) := by
    intro T hTU
    let W_T : Finset V := W.filter fun x => f x ∈ T
    let T₁ : Finset V := T \ K
    let T₂ : Finset V := T ∩ K
    let M_T : Finset V := M.filter fun x => f x ∈ T₂
    have hT₁_sub : T₁ ⊆ W \ M := by
      intro u hu
      have ⟨huT, huK⟩ := Finset.mem_sdiff.mp hu
      rcases Finset.mem_union.mp (hTU huT) with h | h
      · exact h
      · exact absurd h huK
    have hT₂_sub_K : T₂ ⊆ K := Finset.inter_subset_right
    have hT₂_sub_M : T₂ ⊆ M := hT₂_sub_K.trans hK_sub_M
    have hMT_sub_WT : M_T ⊆ W_T := by
      intro x hx
      obtain ⟨hxM, hfx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hMW.subset hxM, (Finset.mem_inter.mp hfx).1⟩
    have hT₁_sub_WT : T₁ ⊆ W_T := by
      intro u hu
      have ⟨huW, huM⟩ := Finset.mem_sdiff.mp (hT₁_sub hu)
      refine Finset.mem_filter.mpr ⟨huW, ?_⟩
      rw [hf_out huM]
      exact (Finset.mem_sdiff.mp hu).1
    -- Lower bound: χ W_T ≤ ρ T via pullback g ∘ f.
    have hle₁ : χ W_T ≤ ρ T := by
      obtain ⟨g, hg_prop, hg_card⟩ := (hρ_min T).1
      have hpull : ∀ p ∈ W_T, ∀ q ∈ W_T, G.Adj p q → g (f p) ≠ g (f q) := by
        intro p hp q hq hpq
        have ⟨hpW, hfpT⟩ := Finset.mem_filter.mp hp
        have ⟨hqW, hfqT⟩ := Finset.mem_filter.mp hq
        refine hg_prop (f p) hfpT (f q) hfqT ?_
        by_cases hpM : p ∈ M <;> by_cases hqM : q ∈ M
        · have hcpq : c p ≠ c q := hc_prop p hpM q hqM hpq
          have hfpq : f p ≠ f q := fun heq => hcpq (by rw [← hf_c hpM, ← hf_c hqM, heq])
          exact ⟨hfpq, Or.inl ⟨hf_mem_K hpM, hf_mem_K hqM⟩⟩
        · have hadj : G.Adj q (f p) :=
            hmod_adj (Finset.mem_sdiff.mpr ⟨hqW, hqM⟩) hpM (hK_sub_M (hf_mem_K hpM)) hpq.symm
          rw [hf_out hqM]
          exact ⟨G.ne_of_adj hadj.symm, Or.inr hadj.symm⟩
        · have hadj : G.Adj p (f q) :=
            hmod_adj (Finset.mem_sdiff.mpr ⟨hpW, hpM⟩) hqM (hK_sub_M (hf_mem_K hqM)) hpq
          rw [hf_out hpM]
          exact ⟨G.ne_of_adj hadj, Or.inr hadj⟩
        · rw [hf_out hpM, hf_out hqM]
          exact ⟨G.ne_of_adj hpq, Or.inr hpq⟩
      have himg : W_T.image (fun x => g (f x)) ⊆ T.image g := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_image_of_mem g (Finset.mem_filter.mp hx).2
      calc χ W_T ≤ (W_T.image (fun x => g (f x))).card := hχ_le hpull
        _ ≤ (T.image g).card := Finset.card_le_card himg
        _ = ρ T := hg_card
    -- Upper bound: ρ T ≤ χ W_T. First show T₂.card ≤ χ M_T.
    have hT₂_le_χMT : T₂.card ≤ χ M_T := by
      obtain ⟨d, hd_prop, hd_card⟩ := (hχ_min M_T).1
      let c' : V → ℕ := fun x => if x ∈ M_T then 2 * d x else 2 * c x + 1
      have hc' : ∀ p ∈ M, ∀ q ∈ M, G.Adj p q → c' p ≠ c' q := by
        intro p hp q hq hpq
        by_cases hp' : p ∈ M_T <;> by_cases hq' : q ∈ M_T
        · simp only [c', hp', hq', ↓reduceIte]
          have := hd_prop p hp' q hq' hpq
          omega
        · simp only [c', hp', hq', ↓reduceIte]; omega
        · simp only [c', hp', hq', ↓reduceIte]; omega
        · simp only [c', hp', hq', ↓reduceIte]
          have := hc_prop p hp q hq hpq
          omega
      have himg_sub : M.image c' ⊆
          (M_T.image d).image (fun n => 2 * n) ∪
          ((M \ M_T).image c).image (fun n => 2 * n + 1) := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        by_cases hx' : x ∈ M_T
        · simp only [c', hx', ↓reduceIte]
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx'))
        · simp only [c', hx', ↓reduceIte]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)))
      have hrem_card : ((M \ M_T).image c).card ≤ (K \ T₂).card := by
        have hsub_inj : Set.InjOn rep (((M \ M_T).image c) : Set ℕ) :=
          hrep_inj.mono (Finset.coe_subset.mpr (Finset.image_subset_image Finset.sdiff_subset))
        have hsub_K : ((M \ M_T).image c).image rep ⊆ K \ T₂ := by
          intro u hu
          obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcol
          obtain ⟨hxM, hxMT⟩ := Finset.mem_sdiff.mp hx
          have hfx_eq : rep (c x) = f x := by simp [f, hxM]
          rw [hfx_eq]
          refine Finset.mem_sdiff.mpr ⟨hf_mem_K hxM, fun hfxT₂ => hxMT ?_⟩
          exact Finset.mem_filter.mpr ⟨hxM, hfxT₂⟩
        rw [← Finset.card_image_of_injOn hsub_inj]
        exact Finset.card_le_card hsub_K
      have hcard_le : K.card ≤ χ M_T + (K \ T₂).card := by
        rw [hK_card]
        calc χ M ≤ (M.image c').card := hχ_le hc'
          _ ≤ ((M_T.image d).image (fun n => 2 * n) ∪
              ((M \ M_T).image c).image (fun n => 2 * n + 1)).card :=
              Finset.card_le_card himg_sub
          _ ≤ ((M_T.image d).image (fun n => 2 * n)).card +
              (((M \ M_T).image c).image (fun n => 2 * n + 1)).card :=
              Finset.card_union_le _ _
          _ ≤ (M_T.image d).card + ((M \ M_T).image c).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ χ M_T + (K \ T₂).card := Nat.add_le_add hd_card.le hrem_card
      have hsdiff_eq : (K \ T₂).card = K.card - T₂.card :=
        Finset.card_sdiff_of_subset hT₂_sub_K
      have hT₂_le_K : T₂.card ≤ K.card := Finset.card_le_card hT₂_sub_K
      omega
    -- Now lift an optimal coloring g of G on W_T to a proper coloring h of J on T.
    have hle₂ : ρ T ≤ χ W_T := by
      obtain ⟨g, hg_prop, hg_card⟩ := (hχ_min W_T).1
      have hcard_emb : Fintype.card T₂ ≤ Fintype.card (M_T.image g) := by
        simp only [Fintype.card_coe]
        exact hT₂_le_χMT.trans (hχ_le fun p hp q hq =>
          hg_prop p (hMT_sub_WT hp) q (hMT_sub_WT hq))
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
      let h : V → ℕ := fun u => if hu : u ∈ T₂ then (e ⟨u, hu⟩).val else g u
      have hh_prop : ∀ p ∈ T, ∀ q ∈ T, J.Adj p q → h p ≠ h q := by
        intro p hp q hq hpq
        by_cases hp2 : p ∈ T₂ <;> by_cases hq2 : q ∈ T₂
        · simp only [h, hp2, hq2, ↓reduceDIte]
          intro heq
          have : (⟨p, hp2⟩ : T₂) = ⟨q, hq2⟩ := e.injective (Subtype.ext heq)
          exact hpq.1 (congrArg Subtype.val this)
        · have hq1 : q ∈ T₁ := Finset.mem_sdiff.mpr ⟨hq, fun hK => hq2 (Finset.mem_inter.mpr ⟨hq, hK⟩)⟩
          have hqK : q ∉ K := (Finset.mem_sdiff.mp hq1).2
          have hadj_qp : G.Adj q p := by
            rcases hpq.2 with ⟨_, hK⟩ | hg
            · exact absurd hK hqK
            · exact hg.symm
          obtain ⟨x, hxMT, hgx⟩ := Finset.mem_image.mp (e ⟨p, hp2⟩).property
          have hqx : G.Adj q x := hmod_adj (hT₁_sub hq1) (hT₂_sub_M hp2)
            (Finset.mem_filter.mp hxMT).1 hadj_qp
          simp only [h, hp2, hq2, ↓reduceDIte]
          rw [← hgx]
          exact hg_prop x (hMT_sub_WT hxMT) q (hT₁_sub_WT hq1) hqx.symm
        · have hp1 : p ∈ T₁ := Finset.mem_sdiff.mpr ⟨hp, fun hK => hp2 (Finset.mem_inter.mpr ⟨hp, hK⟩)⟩
          have hpK : p ∉ K := (Finset.mem_sdiff.mp hp1).2
          have hadj_pq : G.Adj p q := by
            rcases hpq.2 with ⟨hK, _⟩ | hg
            · exact absurd hK hpK
            · exact hg
          obtain ⟨x, hxMT, hgx⟩ := Finset.mem_image.mp (e ⟨q, hq2⟩).property
          have hpx : G.Adj p x := hmod_adj (hT₁_sub hp1) (hT₂_sub_M hq2)
            (Finset.mem_filter.mp hxMT).1 hadj_pq
          simp only [h, hp2, hq2, ↓reduceDIte]
          rw [← hgx]
          exact hg_prop p (hT₁_sub_WT hp1) x (hMT_sub_WT hxMT) hpx
        · have hp1 : p ∈ T₁ := Finset.mem_sdiff.mpr ⟨hp, fun hK => hp2 (Finset.mem_inter.mpr ⟨hp, hK⟩)⟩
          have hq1 : q ∈ T₁ := Finset.mem_sdiff.mpr ⟨hq, fun hK => hq2 (Finset.mem_inter.mpr ⟨hq, hK⟩)⟩
          have hadj_pq : G.Adj p q := by
            rcases hpq.2 with ⟨hK, _⟩ | hg
            · exact absurd hK (Finset.mem_sdiff.mp hp1).2
            · exact hg
          simp only [h, hp2, hq2, ↓reduceDIte]
          exact hg_prop p (hT₁_sub_WT hp1) q (hT₁_sub_WT hq1) hadj_pq
      have himg : T.image h ⊆ W_T.image g := by
        intro n hn
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
        by_cases hu2 : u ∈ T₂
        · simp only [h, hu2, ↓reduceDIte]
          exact Finset.image_subset_image hMT_sub_WT (e ⟨u, hu2⟩).property
        · simp only [h, hu2, ↓reduceDIte]
          have hu1 : u ∈ T₁ := Finset.mem_sdiff.mpr ⟨hu, fun hK => hu2 (Finset.mem_inter.mpr ⟨hu, hK⟩)⟩
          exact Finset.mem_image_of_mem g (hT₁_sub_WT hu1)
      calc ρ T ≤ (T.image h).card := hρ_le hh_prop
        _ ≤ (W_T.image g).card := Finset.card_le_card himg
        _ = χ W_T := hg_card
    exact le_antisymm hle₂ hle₁
  -- Rank of U equals χ W.
  have hρU : ρ U = χ W := by
    rw [hfiber U subset_rfl]
    have hfilt : W.filter (fun x => f x ∈ U) = W :=
      Finset.filter_true_of_mem fun x hx => hmaps hx
    rw [hfilt]
  -- Clique bound in J on U.
  have hcliqueJ : ∀ Q ⊆ U, J.IsClique (Q : Set V) → Q.card < ρ U := by
    intro Q hQU hQcl
    rw [hρU]
    let Q₁ : Finset V := Q \ K
    let Q₂ : Finset V := Q ∩ K
    have hQ₁_sub : Q₁ ⊆ W \ M := by
      intro u hu
      have ⟨huQ, huK⟩ := Finset.mem_sdiff.mp hu
      rcases Finset.mem_union.mp (hQU huQ) with h | h
      · exact h
      · exact absurd h huK
    have hQ₁_cl : G.IsClique (Q₁ : Set V) := by
      intro p hp q hq hpq
      have hJpq : J.Adj p q := hQcl (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 hpq
      rcases hJpq.2 with ⟨hK, _⟩ | hg
      · exact absurd hK (Finset.mem_sdiff.mp hp).2
      · exact hg
    by_cases hQ₂_empty : Q₂ = ∅
    · have hQ_eq : Q = Q₁ := by
        ext u
        constructor
        · intro hu
          refine Finset.mem_sdiff.mpr ⟨hu, fun huK => ?_⟩
          have : u ∈ Q₂ := Finset.mem_inter.mpr ⟨hu, huK⟩
          simp [hQ₂_empty] at this
        · exact fun hu => (Finset.mem_sdiff.mp hu).1
      rw [hQ_eq]
      exact hclique Q₁ (hQ₁_sub.trans Finset.sdiff_subset) hQ₁_cl
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ₂_empty
      have ⟨hv₀Q, hv₀K⟩ := Finset.mem_inter.mp hv₀
      have hcross : ∀ p ∈ Q₁, ∀ x ∈ M, G.Adj p x := by
        intro p hp x hx
        have ⟨hpQ, hpK⟩ := Finset.mem_sdiff.mp hp
        have hne : p ≠ v₀ := fun heq => hpK (heq ▸ hv₀K)
        have hJ : J.Adj p v₀ := hQcl hpQ hv₀Q hne
        have hadj : G.Adj p v₀ := by
          rcases hJ.2 with ⟨hK, _⟩ | hg
          · exact absurd hK hpK
          · exact hg
        exact hmod_adj (hQ₁_sub hp) (hK_sub_M hv₀K) hx hadj
      have hsum_le : Q₁.card + K.card ≤ χ (Q₁ ∪ M) := by
        obtain ⟨g, hg_prop, hg_card⟩ := (hχ_min (Q₁ ∪ M)).1
        have hdisj_img : Disjoint (Q₁.image g) (M.image g) := by
          rw [Finset.disjoint_left]
          intro col hA hB
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hB
          exact hg_prop p (Finset.mem_union_left _ hp) x (Finset.mem_union_right _ hx)
            (hcross p hp x hx) hgx.symm
        have hQ₁_img : (Q₁.image g).card = Q₁.card :=
          Finset.card_image_of_injOn fun p hp q hq heq => by
            by_contra hne
            exact hg_prop p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)
              (hQ₁_cl hp hq hne) heq
        have hM_img : K.card ≤ (M.image g).card := by
          rw [hK_card]
          exact hχ_le fun p hp q hq =>
            hg_prop p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq)
        calc Q₁.card + K.card ≤ (Q₁.image g).card + (M.image g).card := by omega
          _ = ((Q₁ ∪ M).image g).card := by
            rw [Finset.image_union, Finset.card_union_of_disjoint hdisj_img]
          _ = χ (Q₁ ∪ M) := hg_card
      have hQ_card : Q.card = Q₁.card + Q₂.card := by
        rw [← Finset.card_sdiff_add_card_inter Q K]
      by_contra hnotlt
      have hle_W : χ W ≤ χ (Q₁ ∪ M) := by
        have hQ₂_le : Q₂.card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hQ₁M_sub : Q₁ ∪ M ⊆ W :=
        Finset.union_subset (hQ₁_sub.trans Finset.sdiff_subset) hMW.subset
      have hQ₁M_eq : Q₁ ∪ M = W := by
        by_contra hne
        obtain ⟨w, hwW, hwN⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hQ₁M_sub, hne⟩)
        have hsub_er : Q₁ ∪ M ⊆ W.erase w :=
          fun u hu => Finset.mem_erase.mpr ⟨fun heq => hwN (heq ▸ hu), hQ₁M_sub hu⟩
        have := (hχ_mono hsub_er).trans_lt (hcrit w hwW)
        omega
      have hWM_eq : W \ M = Q₁ := by
        ext u
        constructor
        · intro hu
          have ⟨huW, huM⟩ := Finset.mem_sdiff.mp hu
          rw [← hQ₁M_eq] at huW
          exact (Finset.mem_union.mp huW).elim id (fun h => absurd h huM)
        · exact fun hu => hQ₁_sub hu
      have hWM_ne : (W \ M).Nonempty := by
        obtain ⟨w, hwW, hwM⟩ := Finset.exists_of_ssubset hMW
        exact ⟨w, Finset.mem_sdiff.mpr ⟨hwW, hwM⟩⟩
      exact hnojoin M hMW.subset hM_ne hWM_ne fun p hp q hq =>
        hcross p (hWM_eq ▸ hp) q hq
  exact ⟨hU_ssub_W, hmaps, hρU, hcliqueJ, hfiber⟩
