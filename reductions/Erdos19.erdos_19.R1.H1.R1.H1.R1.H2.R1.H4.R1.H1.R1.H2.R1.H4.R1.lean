import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-!
# Reduction of the full-support H4 leaf

An eight-color bound for the large blocks leads to three remaining cases for
the pair edges of the peeled core. If the large-block palette and the maximum
pair degree sum to at most twelve, matching absorption closes the case.
-/

namespace E19H1H2H4

open Finset
open scoped Classical

/-- Blocks of size `≥ 3` in `L`. -/
private def L3 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun b => 3 ≤ b.card

/-- Proper coloring of a block family `K` with `k` colors. -/
private def ProperCol (K : Finset (Finset (Fin 12))) (k : ℕ) (c : ↑K → Fin k) : Prop :=
  ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

/-- A pair edge between two tight vertices misses at least one large-block color.
Each endpoint is incident to at most `(k - 1) / 2` large blocks. Absorb a matching
in each color on the remaining tight vertices. -/
private theorem color_of_core_palette (M : Space)
    (hsize : ∀ a ∈ M, 2 ≤ a.card)
    (hbudget : ∀ v : Fin 12, (M.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((M.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 11)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(M.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcap : ∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := M.filter fun b => 3 ≤ b.card
  let L2 := M.filter fun e => e.card = 2
  let D : Block := univ.filter fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12
  let S : Fin k → Block := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (mem_filter.mp he).2
  -- Build sequential vertex-disjoint matchings inside D \ S_c by induction on i ≤ k
  have hseq : ∀ i : ℕ, i ≤ k →
      ∃ N : Fin k → Finset (Finset (Fin 12)),
        (∀ c : Fin k, N c ⊆ L2) ∧
        (∀ c : Fin k, i ≤ c.1 → N c = ∅) ∧
        (∀ c : Fin k, ∀ e ∈ N c, e ⊆ D \ S c) ∧
        (∀ c : Fin k, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c : Fin k, c.1 < i →
          ∀ e ∈ L2, ¬ (e ⊆ (D \ (Finset.univ.biUnion N).biUnion id) \ S c)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun c hc => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨N, hNL2, hNzero, hNsub, hNmatch, hNmax⟩ := ih (by omega)
      let ci : Fin k := ⟨i, by omega⟩
      let R : Finset (Fin 12) := D \ (Finset.univ.biUnion N).biUnion id
      obtain ⟨Mi, hMiL2, hMiU, hMimatch, hMimax⟩ := E19H1H2Analytic.exists_maximal_matching L2 h2L2 _ (R \ S ci) rfl
      let N' : Fin k → Finset (Finset (Fin 12)) := fun c => if c = ci then Mi else N c
      have hU_sub : (Finset.univ.biUnion N).biUnion id ⊆ (Finset.univ.biUnion N').biUnion id := by
        intro v hv
        obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
        have hcne : c ≠ ci := by
          intro hceq
          rw [hceq] at hec
          rw [hNzero ci (le_refl _)] at hec
          exact Finset.notMem_empty _ hec
        refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩, hve⟩
        dsimp only [N']; rw [if_neg hcne]; exact hec
      refine ⟨N', ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs; exact hMiL2; exact hNL2 c
      · intro c hc; dsimp only [N']
        have hne : c ≠ ci := fun h => by have := congrArg Fin.val h; dsimp only [ci] at this; omega
        rw [if_neg hne]; exact hNzero c (by omega)
      · intro c e he; dsimp only [N'] at he; split_ifs at he with hceq
        · subst hceq
          have h1 := hMiU e he
          exact fun z hz => Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (h1 hz)).1).1, (Finset.mem_sdiff.mp (h1 hz)).2⟩
        · exact hNsub c e he
      · intro c; dsimp only [N']; split_ifs; exact hMimatch; exact hNmatch c
      · intro c hc e heL2 hsub
        by_cases hceq : c = ci
        · subst hceq
          refine hMimax e heL2 (fun z hz => ?_)
          have hz1 := Finset.mem_sdiff.mp (hsub hz)
          have hz2 := Finset.mem_sdiff.mp hz1.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz2.1, ?_⟩, hz1.2⟩, ?_⟩
          · intro hmem; exact hz2.2 (hU_sub hmem)
          · intro hmem
            obtain ⟨e', he', hze'⟩ := Finset.mem_biUnion.mp hmem
            exact hz2.2 (Finset.mem_biUnion.mpr ⟨e',
              Finset.mem_biUnion.mpr ⟨ci, Finset.mem_univ _, by dsimp only [N']; rw [if_pos rfl]; exact he'⟩, hze'⟩)
        · have hlt : c.1 < i := by
            have : c.1 ≠ i := fun h => hceq (Fin.ext h)
            omega
          refine hNmax c hlt e heL2 (fun z hz => ?_)
          have hz1 := Finset.mem_sdiff.mp (hsub hz)
          have hz2 := Finset.mem_sdiff.mp hz1.1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz2.1, fun hmem => hz2.2 (hU_sub hmem)⟩, hz1.2⟩
  obtain ⟨N, hNL2, _, hNsub, hNmatch, hNmax⟩ := hseq k le_rfl
  let U := univ.biUnion N
  have hNL3 : ∀ (A : ↑L3) (e : Block), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    rw [disjoint_left]
    intro v hvA hve
    have hvS : v ∈ S (c3 A) := mem_biUnion.mpr
      ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩
    exact (mem_sdiff.mp (hNsub (c3 A) e he hve)).2 hvS
  have hdeg : ∀ v : Fin 12,
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card ≤ 12 := fun v =>
    (Nat.add_le_add_left (card_le_card sdiff_subset) k).trans (hcap v)
  have htight : ∀ v : Fin 12, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card = 12 →
      v ∈ D \ U.biUnion id := by
    intro v hv
    let F := M.filter fun e => e.card = 2 ∧ v ∈ e
    have hs : F \ U ⊆ F := sdiff_subset
    have heq : F \ U = F := eq_of_subset_of_card_le hs (by
      have := hcap v
      change k + F.card ≤ 12 at this
      change k + (F \ U).card = 12 at hv
      omega)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change k + (F \ U).card = 12 at hv
      rwa [heq] at hv
    · intro h
      obtain ⟨e, heU, hve⟩ := mem_biUnion.mp h
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp heU
      obtain ⟨heM, he2⟩ := mem_filter.mp (hNL2 c hec)
      have heF : e ∈ F := mem_filter.mpr ⟨heM, he2, hve⟩
      exact (mem_sdiff.mp (heq.symm ▸ heF : e ∈ F \ U)).2 heU
  let used (v : Fin 12) : Finset (Fin k) := univ.filter fun c => v ∈ S c
  have hused (v : Fin 12) : (used v).card ≤ (L3.filter fun b => v ∈ b).card := by
    have hsub : used v ⊆ (L3.attach.filter fun A => v ∈ A.1).image c3 := by
      intro c hc
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hA).2⟩
    have heq : (L3.attach.filter fun A => v ∈ A.1).card = (L3.filter fun b => v ∈ b).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩
      · intro A _ B _ he; exact Subtype.ext he
      · intro b hb
        obtain ⟨hb, hv⟩ := mem_filter.mp hb
        exact ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩
    rw [← heq]
    exact (card_le_card hsub).trans card_image_le
  have hfree_pair {u v : Fin 12} (hu : u ∈ D) (hv : v ∈ D) :
      ∃ c : Fin k, u ∉ S c ∧ v ∉ S c := by
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have hbu := hbudget u
    have hbv := hbudget v
    have huused := hused u
    have hvused := hused v
    have hcard : (used u ∪ used v).card < k := by
      have := card_union_le (used u) (used v)
      change _ + 2 * (L3.filter (fun b => u ∈ b)).card ≤ 11 at hbu
      change _ + 2 * (L3.filter (fun b => v ∈ b)).card ≤ 11 at hbv
      omega
    obtain ⟨c, hc⟩ : ∃ c : Fin k, c ∉ used u ∪ used v := by
      by_contra h
      push Not at h
      rw [eq_univ_iff_forall.mpr h, card_univ, Fintype.card_fin] at hcard
      omega
    exact ⟨c, fun hu => hc (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu⟩)),
      fun hv => hc (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hv⟩))⟩
  refine E19H1H2Analytic.color_of_match_absorb_fournier_12 M hsize k hk c3 N hc3 hNmatch
    hNL3 hdeg ?_
  intro B hB hne
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  have hempty : ((L2 \ U).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨he', _, heB⟩ := mem_filter.mp he
    have he2 := (mem_sdiff.mp he').1
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (h2L2 e he2)
    have hu := htight u (mem_filter.mp (hB (heB (by simp)))).2
    have hv := htight v (mem_filter.mp (hB (heB (by simp)))).2
    obtain ⟨c, huc, hvc⟩ := hfree_pair (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
    apply hNmax c c.isLt _ he2
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_sdiff.mpr ⟨hu, huc⟩
    · exact mem_sdiff.mpr ⟨hv, hvc⟩
  change ((L2 \ U).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
  rw [hempty, card_empty]
  omega

private abbrev Colorable (K : Space) (k : ℕ) : Prop :=
  ∃ c : K → Fin k, ProperCol K k c

private abbrev PairDegree (M : Space) (v : Fin 12) : ℕ :=
  (M.filter fun e => e.card = 2 ∧ v ∈ e).card

private structure Setup (L : Space) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  covers : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  upper : ∀ a ∈ L, a.card ≤ 5
  five_lower : 1 ≤ (L.filter fun b => b.card = 5).card
  five_upper : (L.filter fun b => b.card = 5).card ≤ 2
  lines_lower : 28 ≤ L.card
  lines_upper : L.card ≤ 35
  large_lower : 7 ≤ (L3 L).card
  large_upper : (L3 L).card ≤ 15
  support : ((L3 L).biUnion id).card = 12
  not_six : ¬ Colorable (L3 L) 6

private structure Core (L M : Space) : Prop where
  subset : M ⊆ L
  contains_large : ∀ a ∈ L, 3 ≤ a.card → a ∈ M
  peeled : ∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card
  card_core : 19 ≤ M.card
  has_pair : ∃ e ∈ M, e.card = 2

private theorem color_of_palette {L M : Space} (h : Setup L) (core : Core L M)
    {k : ℕ} (hk : k ≤ 12) (hc : Colorable (L3 L) k)
    (hcap : ∀ v, k + PairDegree M v ≤ 12) : Colorable M 12 := by
  have heq : L3 M = L3 L := by
    ext a
    simp only [L3, mem_filter]
    exact ⟨fun ⟨ha, hs⟩ => ⟨core.subset ha, hs⟩,
      fun ⟨ha, hs⟩ => ⟨core.contains_large a ha hs, hs⟩⟩
  rw [← heq] at hc
  obtain ⟨c, hc⟩ := hc
  apply color_of_core_palette M (fun a ha => h.size a (core.subset ha)) _ k hk c hc hcap
  intro v
  have hfilt : (L3 L).filter (fun b => v ∈ b) = L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) := by
    ext b
    simp [L3, and_assoc]
  change PairDegree M v + 2 * ((L3 M).filter fun b => v ∈ b).card ≤ 11
  rw [heq, hfilt]
  exact E19H4Analytic.deg2_add_two_L3_le_11 L M core.subset h.size h.linear h.covers v

end E19H1H2H4

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

open E19H1H2H4
open scoped Classical

/-- Color the large blocks with eight colors when there are more than eight blocks. -/
def H1 : Prop := ∀ L : Space, Setup L → 9 ≤ (L3 L).card → Colorable (L3 L) 8

/-- Pair degree five with eight colors required on the large blocks. -/
def H2 : Prop := ∀ L M : Space, Setup L → Core L M →
  (∀ v, PairDegree M v ≤ 5) → (∃ v, PairDegree M v = 5) →
  ¬ Colorable (L3 L) 7 → Colorable (L3 L) 8 → Colorable M 12

/-- Pair degree six with seven or eight colors required on the large blocks. -/
def H3 : Prop := ∀ L M : Space, Setup L → Core L M →
  (∀ v, PairDegree M v ≤ 6) → (∃ v, PairDegree M v = 6) →
  Colorable (L3 L) 8 → Colorable M 12

/-- Pair degree at least seven with an eight-coloring of the large blocks. -/
def H4 : Prop := ∀ L M : Space, Setup L → Core L M →
  (∃ v, 7 ≤ PairDegree M v) → Colorable (L3 L) 8 → Colorable M 12

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 L hs hl hc hu hf₁ hf₂ h28 h35 h7 h15 hsup hn6 hpack
  have h : Setup L := ⟨hs, hl, hc, hu, hf₁, hf₂, h28, h35, h7, h15, hsup, hn6⟩
  obtain ⟨S, hSL, hlarge, hpeeled, h19, hpair, _, _⟩ := hpack
  obtain ⟨M, hML, hSM, hMpeeled, hext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hpeeled
  have core : Core L M := ⟨hML, fun a ha hsz => hSM (hlarge a ha hsz), hMpeeled,
    h19.trans (Finset.card_le_card hSM),
    ⟨hpair.choose, hSM hpair.choose_spec.1, hpair.choose_spec.2⟩⟩
  have hc8 : Colorable (L3 L) 8 := by
    by_cases hsmall : (L3 L).card ≤ 8
    · let embed := (L3 L).equivFinOfCardEq rfl
      refine ⟨fun A => Fin.castLE hsmall (embed A), fun A B hne _ heq => ?_⟩
      exact hne (embed.injective (Fin.castLE_injective hsmall heq))
    · exact h1 L h (by omega)
  apply hext
  by_cases hdeg4 : ∀ v, PairDegree M v ≤ 4
  · exact color_of_palette h core (by decide) hc8 (fun v => by have := hdeg4 v; omega)
  by_cases hdeg5 : ∀ v, PairDegree M v ≤ 5
  · by_cases hc7 : Colorable (L3 L) 7
    · exact color_of_palette h core (by decide) hc7 (fun v => by have := hdeg5 v; omega)
    push Not at hdeg4
    obtain ⟨v, hv⟩ := hdeg4
    exact h2 L M h core hdeg5 ⟨v, by have := hdeg5 v; omega⟩ hc7 hc8
  by_cases hdeg6 : ∀ v, PairDegree M v ≤ 6
  · push Not at hdeg5
    obtain ⟨v, hv⟩ := hdeg5
    exact h3 L M h core hdeg6 ⟨v, by have := hdeg6 v; omega⟩ hc8
  push Not at hdeg6
  obtain ⟨v, hv⟩ := hdeg6
  exact h4 L M h core ⟨v, by omega⟩ hc8

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
