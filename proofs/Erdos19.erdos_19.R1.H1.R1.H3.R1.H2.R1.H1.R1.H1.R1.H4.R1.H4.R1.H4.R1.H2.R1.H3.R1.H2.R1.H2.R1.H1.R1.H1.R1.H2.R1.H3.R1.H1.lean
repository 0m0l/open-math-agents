import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1` (`k_4 = 2` Case 2 Half 1)
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Pure `W`-star list-edge-coloring in `Fin 7`: if `H` is a star centered at `q` with leaves in `W`,
every edge `{q, w} ∈ H` has `1 ≤ |Avq \ Forb w|`, `|H| + 1 ≤ |Avq|`, and `|Forb w₁ ∩ Forb w₂| ≤ 1`
for all `w₁ ≠ w₂ ∈ W`, then `H` admits a proper edge-coloring `col : Block13 → Fin 7`. -/
lemma color_star_W_hall (q : Fin 13) (W : Block13) (hqnW : q ∉ W)
    (H : Finset Block13) (hH : ∀ e ∈ H, ∃ w ∈ W, e = {q, w})
    (Avq : Finset (Fin 7)) (Forb : Fin 13 → Finset (Fin 7))
    (hAvq : H.card + 1 ≤ Avq.card)
    (hL1 : ∀ e ∈ H, ∀ w ∈ W, e = {q, w} → 1 ≤ (Avq \ Forb w).card)
    (hinter1 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb w₁ ∩ Forb w₂).card ≤ 1) :
    ∃ col : Block13 → Fin 7,
      (∀ e ∈ H, ∀ w ∈ W, e = {q, w} → col e ∈ Avq \ Forb w) ∧
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → col e₁ ≠ col e₂) := by
  let leaf (e : ↑H) : Fin 13 := Classical.choose (hH e.1 e.2)
  have hleafW : ∀ e : ↑H, leaf e ∈ W := fun e => (Classical.choose_spec (hH e.1 e.2)).1
  have hleaf_eq : ∀ e : ↑H, e.1 = {q, leaf e} := fun e => (Classical.choose_spec (hH e.1 e.2)).2
  have hleaf_inj : ∀ e₁ e₂ : ↑H, leaf e₁ = leaf e₂ → e₁ = e₂ := fun e₁ e₂ h =>
    Subtype.ext (by rw [hleaf_eq e₁, hleaf_eq e₂, h])
  let t : ↑H → Finset (Fin 7) := fun e => Avq \ Forb (leaf e)
  have hHall : ∀ s : Finset ↑H, s.card ≤ (s.biUnion t).card := fun s => by
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hs1 : s.card = 1
      · obtain ⟨e0, he0⟩ := card_eq_one.mp hs1
        rw [he0, singleton_biUnion, card_singleton]
        exact hL1 e0.1 e0.2 (leaf e0) (hleafW e0) (hleaf_eq e0)
      · have hs2 : 2 ≤ s.card := by omega
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (by omega : 1 < s.card)
        have hwne : leaf e₁ ≠ leaf e₂ := fun h => hne (hleaf_inj e₁ e₂ h)
        have hsub : Avq \ (Forb (leaf e₁) ∩ Forb (leaf e₂)) ⊆ s.biUnion t := fun c hc => by
          obtain ⟨hcA, hcnot⟩ := mem_sdiff.mp hc
          by_cases h1 : c ∈ Forb (leaf e₁)
          · have h2 : c ∉ Forb (leaf e₂) := fun h2 => hcnot (mem_inter.mpr ⟨h1, h2⟩)
            exact mem_biUnion.mpr ⟨e₂, he₂, mem_sdiff.mpr ⟨hcA, h2⟩⟩
          · exact mem_biUnion.mpr ⟨e₁, he₁, mem_sdiff.mpr ⟨hcA, h1⟩⟩
        have hcard_ge : Avq.card - 1 ≤ (Avq \ (Forb (leaf e₁) ∩ Forb (leaf e₂))).card := by
          have h1 := card_sdiff_add_card_inter Avq (Forb (leaf e₁) ∩ Forb (leaf e₂))
          have h2 : (Avq ∩ (Forb (leaf e₁) ∩ Forb (leaf e₂))).card ≤ 1 :=
            (card_le_card inter_subset_right).trans (hinter1 (leaf e₁) (hleafW e₁) (leaf e₂) (hleafW e₂) hwne)
          omega
        have hsle : s.card ≤ H.card := by
          have := card_le_card (subset_univ s)
          rwa [card_univ, Fintype.card_coe] at this
        have := card_le_card hsub
        omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨fun e => if he : e ∈ H then f ⟨e, he⟩ else 0, fun e he w hw heqw => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩
  · dsimp only; rw [dif_pos he]
    have hweq : leaf ⟨e, he⟩ = w := by
      have h1 : w ∈ ({q, leaf ⟨e, he⟩} : Block13) := (hleaf_eq ⟨e, he⟩) ▸ heqw ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (by simpa using h1 : w = q ∨ w = leaf ⟨e, he⟩) with h | h
      · exact absurd (h ▸ hw) hqnW
      · exact h.symm
    simpa [t, hweq] using hft ⟨e, he⟩
  · dsimp only; rw [dif_pos h1, dif_pos h2]
    intro heq
    exact hne (congrArg Subtype.val (hfinj heq))

set_option maxHeartbeats 3200000 in
/-- Pure bipartite `K_{2, 4}` list-edge-coloring in `Fin 7` via 2-step recoloring:
if `H ⊆ {{q₁, w}, {q₂, w} | w ∈ W}` has `|Av q₁| ≥ deg_H(q₁) + 2`, `|Av q₂| ≥ deg_H(q₂) + 2`,
`|Forb w| ≤ 5 - deg_H(w)` for all `w ∈ W`, `|Forb w₁ ∩ Forb w₂| ≤ 1` for all `w₁ ≠ w₂ ∈ W`,
`1 ≤ |Av q_i \ Forb w|` for every `{q_i, w} ∈ H`, and `2 ≤ |(Av q₁ \ Forb w) ∪ (Av q₂ \ Forb w)|`
whenever both `{q₁, w}` and `{q₂, w}` are in `H`, then `H` admits a proper `Fin 7`-edge-coloring. -/
lemma color_K24_hall_pass (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (W : Block13) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (H : Finset Block13) (hH : ∀ e ∈ H, ∃ w ∈ W, e = {q₁, w} ∨ e = {q₂, w})
    (Av1 Av2 : Finset (Fin 7)) (Forb : Fin 13 → Finset (Fin 7))
    (hAv1 : (H.filter fun e => q₁ ∈ e).card + 2 ≤ Av1.card)
    (hAv2 : (H.filter fun e => q₂ ∈ e).card + 2 ≤ Av2.card)
    (hinter1 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb w₁ ∩ Forb w₂).card ≤ 1)
    (hL1_1 : ∀ w ∈ W, ({q₁, w} : Block13) ∈ H → 1 ≤ (Av1 \ Forb w).card)
    (hL1_2 : ∀ w ∈ W, ({q₂, w} : Block13) ∈ H → 1 ≤ (Av2 \ Forb w).card)
    (hL2 : ∀ w ∈ W, ({q₁, w} : Block13) ∈ H → ({q₂, w} : Block13) ∈ H →
      2 ≤ ((Av1 \ Forb w) ∪ (Av2 \ Forb w)).card) :
    ∃ col : Block13 → Fin 7,
      (∀ w ∈ W, ({q₁, w} : Block13) ∈ H → col {q₁, w} ∈ Av1 \ Forb w) ∧
      (∀ w ∈ W, ({q₂, w} : Block13) ∈ H → col {q₂, w} ∈ Av2 \ Forb w) ∧
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  let Valid (P : Finset Block13) (col : Block13 → Fin 7) : Prop :=
    P ⊆ H ∧
    (∀ w ∈ W, ({q₁, w} : Block13) ∈ P → col {q₁, w} ∈ Av1 \ Forb w) ∧
    (∀ w ∈ W, ({q₂, w} : Block13) ∈ P → col {q₂, w} ∈ Av2 \ Forb w) ∧
    (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)
  -- Helper: given any Valid P col and uncolored e ∈ H \ P, we can construct a Valid P' col' with P'.card > P.card!
  have hstep : ∀ (P : Finset Block13) (col : Block13 → Fin 7), Valid P col → P ≠ H →
      ∃ P' : Finset Block13, ∃ col' : Block13 → Fin 7, Valid P' col' ∧ P.card < P'.card := by
    -- Prove symmetric helper for uncolored {qa, w} ∈ H \ P!
    have hsym : ∀ (qa qb : Fin 13) (hqab : qa ≠ qb) (hqaW : qa ∉ W) (hqbW : qb ∉ W)
        (Ava Avb : Finset (Fin 7))
        (hH' : ∀ e ∈ H, ∃ w ∈ W, e = {qa, w} ∨ e = {qb, w})
        (hAva : (H.filter fun e => qa ∈ e).card + 2 ≤ Ava.card)
        (hAvb : (H.filter fun e => qb ∈ e).card + 2 ≤ Avb.card)
        (hL1a : ∀ w ∈ W, ({qa, w} : Block13) ∈ H → 1 ≤ (Ava \ Forb w).card)
        (hL2ab : ∀ w ∈ W, ({qa, w} : Block13) ∈ H → ({qb, w} : Block13) ∈ H →
          2 ≤ ((Ava \ Forb w) ∪ (Avb \ Forb w)).card)
        (P : Finset Block13) (col : Block13 → Fin 7)
        (hPsub : P ⊆ H)
        (hVa : ∀ w ∈ W, ({qa, w} : Block13) ∈ P → col {qa, w} ∈ Ava \ Forb w)
        (hVb : ∀ w ∈ W, ({qb, w} : Block13) ∈ P → col {qb, w} ∈ Avb \ Forb w)
        (hVp : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)
        (w0 : Fin 13) (hw0W : w0 ∈ W) (he0H : ({qa, w0} : Block13) ∈ H) (he0nP : ({qa, w0} : Block13) ∉ P),
        ∃ P' : Finset Block13, ∃ col' : Block13 → Fin 7,
          P' ⊆ H ∧
          (∀ w ∈ W, ({qa, w} : Block13) ∈ P' → col' {qa, w} ∈ Ava \ Forb w) ∧
          (∀ w ∈ W, ({qb, w} : Block13) ∈ P' → col' {qb, w} ∈ Avb \ Forb w) ∧
          (∀ e₁ ∈ P', ∀ e₂ ∈ P', e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) ∧
          P.card < P'.card := by
      intro qa qb hqab hqaW hqbW Ava Avb hH' hAva hAvb hL1a hL2ab
        P col hPsub hVa hVb hVp w0 hw0W he0H he0nP
      let e0 : Block13 := {qa, w0}
      have hcore : ∀ (col1 : Block13 → Fin 7),
            (∀ w ∈ W, ({qa, w} : Block13) ∈ P → col1 {qa, w} ∈ Ava \ Forb w) →
            (∀ w ∈ W, ({qb, w} : Block13) ∈ P → col1 {qb, w} ∈ Avb \ Forb w) →
            (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col1 e₁ ≠ col1 e₂) →
            (∀ c, ({qb, w0} : Block13) ∈ P → Ava \ Forb w0 = {c} → col1 {qb, w0} = c →
              c ∉ (P.filter fun e => qa ∈ e).image col1) →
            ∃ col' : Block13 → Fin 7,
              (∀ w ∈ W, ({qa, w} : Block13) ∈ insert ({qa, w0} : Block13) P → col' {qa, w} ∈ Ava \ Forb w) ∧
              (∀ w ∈ W, ({qb, w} : Block13) ∈ insert ({qa, w0} : Block13) P → col' {qb, w} ∈ Avb \ Forb w) ∧
              (∀ e₁ ∈ insert ({qa, w0} : Block13) P, ∀ e₂ ∈ insert ({qa, w0} : Block13) P,
                e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) := by
        intro col1 hVa hVb hVp hcw_free
        let used (u : Fin 13) : Finset (Fin 7) := (P.filter fun e => u ∈ e).image col1
        let freeA : Finset (Fin 7) := Ava \ used qa
        let freeB : Finset (Fin 7) := Avb \ used qb
        let freeW (w : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb w) \ used w
        have husedA_lt : (used qa).card + 1 ≤ (H.filter fun e => qa ∈ e).card := by
          have hsub : P.filter (fun e => qa ∈ e) ⊆ (H.filter fun e => qa ∈ e).erase e0 := fun e he =>
            mem_erase.mpr ⟨fun h => he0nP (by change e0 ∈ P; rw [← h]; exact (mem_filter.mp he).1),
              mem_filter.mpr ⟨hPsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩⟩
          have h1 := (card_image_le (f := col1)).trans (card_le_card hsub)
          have hmem : e0 ∈ H.filter fun e => qa ∈ e := mem_filter.mpr ⟨he0H, mem_insert_self _ _⟩
          rw [card_erase_of_mem hmem] at h1
          have hpos : 1 ≤ (H.filter fun e => qa ∈ e).card := card_pos.mpr ⟨e0, hmem⟩
          dsimp only [used]; omega
        have husedA_sub : used qa ⊆ Ava := fun c hc => by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hc
          obtain ⟨heP, hqa_e⟩ := mem_filter.mp he
          obtain ⟨w, hwW, rfl | rfl⟩ := hH' e (hPsub heP)
          · exact (mem_sdiff.mp (hVa w hwW heP)).1
          · exfalso
            rcases (by simpa using hqa_e : qa = qb ∨ qa = w) with h | h
            · exact hqab h
            · exact hqaW (h ▸ hwW)
        have hfreeA_ge3 : 3 ≤ freeA.card := by
          rw [card_sdiff_of_subset husedA_sub]; omega
        have husedB_sub : used qb ⊆ Avb := fun c hc => by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hc
          obtain ⟨heP, hqb_e⟩ := mem_filter.mp he
          obtain ⟨w, hwW, rfl | rfl⟩ := hH' e (hPsub heP)
          · exfalso
            rcases (by simpa using hqb_e : qb = qa ∨ qb = w) with h | h
            · exact hqab h.symm
            · exact hqbW (h ▸ hwW)
          · exact (mem_sdiff.mp (hVb w hwW heP)).1
        have hfreeB_ge2 : 2 ≤ freeB.card := by
          have hle : (used qb).card ≤ (H.filter fun e => qb ∈ e).card :=
            card_image_le.trans (card_le_card (filter_subset_filter _ hPsub))
          rw [card_sdiff_of_subset husedB_sub]; omega
        have husedW_disj : ∀ w ∈ W, Disjoint (used w) (Forb w) := fun w hwW =>
          disjoint_left.mpr fun c hc hcF => by
            obtain ⟨e, he, rfl⟩ := mem_image.mp hc
            obtain ⟨heP, hwe⟩ := mem_filter.mp he
            obtain ⟨w', hw'W, rfl | rfl⟩ := hH' e (hPsub heP)
            · have hww' : w = w' := by
                rcases (by simpa using hwe : w = qa ∨ w = w') with h | h
                · exact absurd (h ▸ hwW) hqaW
                · exact h
              subst hww'; exact (mem_sdiff.mp (hVa w hwW heP)).2 hcF
            · have hww' : w = w' := by
                rcases (by simpa using hwe : w = qb ∨ w = w') with h | h
                · exact absurd (h ▸ hwW) hqbW
                · exact h
              subst hww'; exact (mem_sdiff.mp (hVb w hwW heP)).2 hcF
        have hfreeW_card : ∀ w ∈ W, (freeW w).card = 7 - (Forb w).card - (used w).card := fun w hwW => by
          have hsub : used w ⊆ Finset.univ \ Forb w := fun c hc =>
            mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (husedW_disj w hwW) hc⟩
          rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have husedW_eq : ∀ w ∈ W, used w =
            (if ({qa, w} : Block13) ∈ P then {col1 {qa, w}} else ∅) ∪
            (if ({qb, w} : Block13) ∈ P then {col1 {qb, w}} else ∅) := fun w hwW => by
          ext c; simp only [used, mem_image, mem_filter, mem_union]
          constructor
          · rintro ⟨e, ⟨heP, hwe⟩, rfl⟩
            obtain ⟨w', hw'W, rfl | rfl⟩ := hH' e (hPsub heP)
            · have hww' : w = w' := by
                rcases (by simpa using hwe : w = qa ∨ w = w') with h | h
                · exact absurd (h ▸ hwW) hqaW
                · exact h
              subst hww'; left; rw [if_pos heP]; exact mem_singleton_self _
            · have hww' : w = w' := by
                rcases (by simpa using hwe : w = qb ∨ w = w') with h | h
                · exact absurd (h ▸ hwW) hqbW
                · exact h
              subst hww'; right; rw [if_pos heP]; exact mem_singleton_self _
          · rintro (h | h)
            · split_ifs at h with hp
              · rw [mem_singleton.mp h]
                exact ⟨{qa, w}, ⟨hp, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩
              · exact absurd h (notMem_empty _)
            · split_ifs at h with hp
              · rw [mem_singleton.mp h]
                exact ⟨{qb, w}, ⟨hp, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩
              · exact absurd h (notMem_empty _)
        have hpair_ne_ab : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ({qa, w₁} : Block13) ≠ {qb, w₂} := fun w₁ hw1 w₂ hw2 h => by
          have : qa ∈ ({qb, w₂} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : qa = qb ∨ qa = w₂) with h1 | h2
          · exact hqab h1
          · exact hqaW (h2 ▸ hw2)
        have hpair_inj_a : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ({qa, w₁} : Block13) = {qa, w₂} → w₁ = w₂ := fun w₁ hw1 w₂ hw2 h => by
          have : w₁ ∈ ({qa, w₂} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using this : w₁ = qa ∨ w₁ = w₂) with h1 | h2
          · exact absurd (h1 ▸ hw1) hqaW
          · exact h2
        have hpair_inj_b : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ({qb, w₁} : Block13) = {qb, w₂} → w₁ = w₂ := fun w₁ hw1 w₂ hw2 h => by
          have : w₁ ∈ ({qb, w₂} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using this : w₁ = qb ∨ w₁ = w₂) with h1 | h2
          · exact absurd (h1 ▸ hw1) hqbW
          · exact h2
        -- Helper: direct color e0 -> c when c ∈ freeA ∩ freeW w0!
        have hdirect : ∀ c ∈ freeA ∩ freeW w0,
            ∃ col' : Block13 → Fin 7,
              (∀ w ∈ W, ({qa, w} : Block13) ∈ insert e0 P → col' {qa, w} ∈ Ava \ Forb w) ∧
              (∀ w ∈ W, ({qb, w} : Block13) ∈ insert e0 P → col' {qb, w} ∈ Avb \ Forb w) ∧
              (∀ e₁ ∈ insert e0 P, ∀ e₂ ∈ insert e0 P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) := fun c hc => by
          have hcA : c ∈ Ava := (mem_sdiff.mp (mem_inter.mp hc).1).1
          have hcnA : c ∉ used qa := (mem_sdiff.mp (mem_inter.mp hc).1).2
          have hcnF : c ∉ Forb w0 := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hc).2).1).2
          have hcnW : c ∉ used w0 := (mem_sdiff.mp (mem_inter.mp hc).2).2
          refine ⟨fun e => if e = e0 then c else col1 e, fun w hwW he => ?_, fun w hwW he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
          · dsimp only; split_ifs with h
            · have hweq := hpair_inj_a w hwW w0 hw0W h; subst hweq; exact mem_sdiff.mpr ⟨hcA, hcnF⟩
            · exact hVa w hwW ((mem_insert.mp he).resolve_left h)
          · dsimp only
            have hne' : ({qb, w} : Block13) ≠ e0 := (hpair_ne_ab w0 hw0W w hwW).symm
            rw [if_neg hne']; exact hVb w hwW ((mem_insert.mp he).resolve_left hne')
          · dsimp only
            have hnot_eq : ∀ e ∈ P, (e0 ∩ e).Nonempty → col1 e ≠ c := fun e heP hint' hce => by
              obtain ⟨x, hx⟩ := hint'
              have hxe0 : x ∈ e0 := (mem_inter.mp hx).1; have hxe : x ∈ e := (mem_inter.mp hx).2
              rcases (by simpa [e0] using hxe0 : x = qa ∨ x = w0) with rfl | rfl
              · exact hcnA (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, hxe⟩))
              · exact hcnW (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, hxe⟩))
            by_cases h10 : e₁ = e0
            · have h20 : e₂ ≠ e0 := h10 ▸ hne.symm
              rw [if_pos h10, if_neg h20]
              exact (hnot_eq e₂ ((mem_insert.mp h2).resolve_left h20) (h10 ▸ hint)).symm
            · by_cases h20 : e₂ = e0
              · rw [if_neg h10, if_pos h20]
                exact hnot_eq e₁ ((mem_insert.mp h1).resolve_left h10) (by rw [inter_comm]; exact h20 ▸ hint)
              · rw [if_neg h10, if_neg h20]
                exact hVp e₁ ((mem_insert.mp h1).resolve_left h10) e₂ ((mem_insert.mp h2).resolve_left h20) hne hint
        by_cases hdir : (freeA ∩ freeW w0).Nonempty
        · obtain ⟨c, hc⟩ := hdir; exact hdirect c hc
        rw [not_nonempty_iff_eq_empty] at hdir
        -- Helper: 1-step recolor at qa: given e1 = {qa, w'} ∈ P with col1 e1 = c ∈ freeW w0 and d ∈ freeA ∩ freeW w'!
        have h1step_a : ∀ w' ∈ W, ({qa, w'} : Block13) ∈ P →
            col1 {qa, w'} ∈ freeW w0 → ∀ d ∈ freeA ∩ freeW w',
            ∃ col' : Block13 → Fin 7,
              (∀ w ∈ W, ({qa, w} : Block13) ∈ insert e0 P → col' {qa, w} ∈ Ava \ Forb w) ∧
              (∀ w ∈ W, ({qb, w} : Block13) ∈ insert e0 P → col' {qb, w} ∈ Avb \ Forb w) ∧
              (∀ e₁ ∈ insert e0 P, ∀ e₂ ∈ insert e0 P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) := by
          intro w' hw'W he1P hc_fw0 d hd
          let e1 : Block13 := {qa, w'}
          let c : Fin 7 := col1 e1
          have hw'ne : w' ≠ w0 := fun h => he0nP (h ▸ he1P)
          have he1ne0 : e1 ≠ e0 := fun h => hw'ne (hpair_inj_a w' hw'W w0 hw0W h)
          have hcA : c ∈ Ava := (mem_sdiff.mp (hVa w' hw'W he1P)).1
          have hcnF0 : c ∉ Forb w0 := (mem_sdiff.mp (mem_sdiff.mp hc_fw0).1).2
          have hcnW0 : c ∉ used w0 := (mem_sdiff.mp hc_fw0).2
          have hdA : d ∈ Ava := (mem_sdiff.mp (mem_inter.mp hd).1).1
          have hdnA : d ∉ used qa := (mem_sdiff.mp (mem_inter.mp hd).1).2
          have hdnF' : d ∉ Forb w' := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hd).2).1).2
          have hdnW' : d ∉ used w' := (mem_sdiff.mp (mem_inter.mp hd).2).2
          have hcd : c ≠ d := fun h => hdnA (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨he1P, mem_insert_self _ _⟩))
          let col' : Block13 → Fin 7 := fun e => if e = e0 then c else if e = e1 then d else col1 e
          refine ⟨col', fun w hwW he => ?_, fun w hwW he => ?_, fun x₁ h1 x₂ h2 hne hint => ?_⟩
          · dsimp only [col']; split_ifs with h1 h2
            · have hweq := hpair_inj_a w hwW w0 hw0W h1; subst hweq; exact mem_sdiff.mpr ⟨hcA, hcnF0⟩
            · have hweq := hpair_inj_a w hwW w' hw'W h2; subst hweq; exact mem_sdiff.mpr ⟨hdA, hdnF'⟩
            · exact hVa w hwW ((mem_insert.mp he).resolve_left h1)
          · dsimp only [col']
            have hn0 : ({qb, w} : Block13) ≠ e0 := (hpair_ne_ab w0 hw0W w hwW).symm
            have hn1 : ({qb, w} : Block13) ≠ e1 := (hpair_ne_ab w' hw'W w hwW).symm
            rw [if_neg hn0, if_neg hn1]; exact hVb w hwW ((mem_insert.mp he).resolve_left hn0)
          · dsimp only [col']
            have hcheck_c : ∀ e ∈ P, e ≠ e1 → (e0 ∩ e).Nonempty → col1 e ≠ c := fun e heP hne1 hint' hce => by
              obtain ⟨x, hx⟩ := hint'
              rcases (by simpa [e0] using (mem_inter.mp hx).1 : x = qa ∨ x = w0) with rfl | rfl
              · exact hVp e heP e1 he1P hne1 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_self _ _⟩⟩ hce
              · exact hcnW0 (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
            have hcheck_d : ∀ e ∈ P, e ≠ e1 → (e1 ∩ e).Nonempty → col1 e ≠ d := fun e heP _ hint' hde => by
              obtain ⟨x, hx⟩ := hint'
              rcases (by simpa [e1] using (mem_inter.mp hx).1 : x = qa ∨ x = w') with rfl | rfl
              · exact hdnA (hde ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
              · exact hdnW' (hde ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
            by_cases hx10 : x₁ = e0
            · have hx20 : x₂ ≠ e0 := hx10 ▸ hne.symm
              rw [if_pos hx10, if_neg hx20]
              by_cases hx21 : x₂ = e1
              · rw [if_pos hx21]; exact hcd
              · rw [if_neg hx21]; exact (hcheck_c x₂ ((mem_insert.mp h2).resolve_left hx20) hx21 (hx10 ▸ hint)).symm
            · by_cases hx20 : x₂ = e0
              · rw [if_neg hx10, if_pos hx20]
                by_cases hx11 : x₁ = e1
                · rw [if_pos hx11]; exact hcd.symm
                · rw [if_neg hx11]; exact hcheck_c x₁ ((mem_insert.mp h1).resolve_left hx10) hx11 (by rw [inter_comm]; exact hx20 ▸ hint)
              · rw [if_neg hx10, if_neg hx20]
                have hx1P := (mem_insert.mp h1).resolve_left hx10
                have hx2P := (mem_insert.mp h2).resolve_left hx20
                by_cases hx11 : x₁ = e1
                · have hx21 : x₂ ≠ e1 := hx11 ▸ hne.symm
                  rw [if_pos hx11, if_neg hx21]; exact (hcheck_d x₂ hx2P hx21 (hx11 ▸ hint)).symm
                · by_cases hx21 : x₂ = e1
                  · rw [if_neg hx11, if_pos hx21]; exact hcheck_d x₁ hx1P hx11 (by rw [inter_comm]; exact hx21 ▸ hint)
                  · rw [if_neg hx11, if_neg hx21]; exact hVp x₁ hx1P x₂ hx2P hne hint
        -- Helper: 1-step recolor at qb on {qb, w0} ∈ P (with col1 {qb, w0} = cw ∈ freeA) to γ ∈ freeB ∩ freeW w0!
        have h1step_b : ({qb, w0} : Block13) ∈ P → col1 {qb, w0} ∈ freeA → ∀ γ ∈ freeB ∩ freeW w0,
            ∃ col' : Block13 → Fin 7,
              (∀ w ∈ W, ({qa, w} : Block13) ∈ insert e0 P → col' {qa, w} ∈ Ava \ Forb w) ∧
              (∀ w ∈ W, ({qb, w} : Block13) ∈ insert e0 P → col' {qb, w} ∈ Avb \ Forb w) ∧
              (∀ e₁ ∈ insert e0 P, ∀ e₂ ∈ insert e0 P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) := by
          intro hebP hcw_fA γ hγ
          let eb : Block13 := {qb, w0}
          let cw : Fin 7 := col1 eb
          have heb_ne0 : eb ≠ e0 := (hpair_ne_ab w0 hw0W w0 hw0W).symm
          have hcwA : cw ∈ Ava := (mem_sdiff.mp hcw_fA).1
          have hcwnA : cw ∉ used qa := (mem_sdiff.mp hcw_fA).2
          have hcwnF0 : cw ∉ Forb w0 := (mem_sdiff.mp (hVb w0 hw0W hebP)).2
          have hγB : γ ∈ Avb := (mem_sdiff.mp (mem_inter.mp hγ).1).1
          have hγnB : γ ∉ used qb := (mem_sdiff.mp (mem_inter.mp hγ).1).2
          have hγnF0 : γ ∉ Forb w0 := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hγ).2).1).2
          have hγnW0 : γ ∉ used w0 := (mem_sdiff.mp (mem_inter.mp hγ).2).2
          have hcwγ : cw ≠ γ := fun h => hγnB (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨hebP, mem_insert_self _ _⟩))
          let col' : Block13 → Fin 7 := fun e => if e = e0 then cw else if e = eb then γ else col1 e
          refine ⟨col', fun w hwW he => ?_, fun w hwW he => ?_, fun x₁ h1 x₂ h2 hne hint => ?_⟩
          · dsimp only [col']; split_ifs with h1 h2
            · have hweq := hpair_inj_a w hwW w0 hw0W h1; subst hweq; exact mem_sdiff.mpr ⟨hcwA, hcwnF0⟩
            · exact absurd h2 (hpair_ne_ab w hwW w0 hw0W)
            · exact hVa w hwW ((mem_insert.mp he).resolve_left h1)
          · dsimp only [col']
            have hn0 : ({qb, w} : Block13) ≠ e0 := (hpair_ne_ab w0 hw0W w hwW).symm
            rw [if_neg hn0]; split_ifs with h2
            · have hweq := hpair_inj_b w hwW w0 hw0W h2; subst hweq; exact mem_sdiff.mpr ⟨hγB, hγnF0⟩
            · exact hVb w hwW ((mem_insert.mp he).resolve_left hn0)
          · dsimp only [col']
            have hcheck_cw : ∀ e ∈ P, e ≠ eb → (e0 ∩ e).Nonempty → col1 e ≠ cw := fun e heP hneb hint' hce => by
              obtain ⟨x, hx⟩ := hint'
              rcases (by simpa [e0] using (mem_inter.mp hx).1 : x = qa ∨ x = w0) with rfl | rfl
              · exact hcwnA (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
              · exact hVp e heP eb hebP hneb ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩ hce
            have hcheck_γ : ∀ e ∈ P, e ≠ eb → (eb ∩ e).Nonempty → col1 e ≠ γ := fun e heP _ hint' hγe => by
              obtain ⟨x, hx⟩ := hint'
              rcases (by simpa [eb] using (mem_inter.mp hx).1 : x = qb ∨ x = w0) with rfl | rfl
              · exact hγnB (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
              · exact hγnW0 (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
            by_cases hx10 : x₁ = e0
            · have hx20 : x₂ ≠ e0 := hx10 ▸ hne.symm
              rw [if_pos hx10, if_neg hx20]
              by_cases hx2b : x₂ = eb
              · rw [if_pos hx2b]; exact hcwγ
              · rw [if_neg hx2b]; exact (hcheck_cw x₂ ((mem_insert.mp h2).resolve_left hx20) hx2b (hx10 ▸ hint)).symm
            · by_cases hx20 : x₂ = e0
              · rw [if_neg hx10, if_pos hx20]
                by_cases hx1b : x₁ = eb
                · rw [if_pos hx1b]; exact hcwγ.symm
                · rw [if_neg hx1b]; exact hcheck_cw x₁ ((mem_insert.mp h1).resolve_left hx10) hx1b (by rw [inter_comm]; exact hx20 ▸ hint)
              · rw [if_neg hx10, if_neg hx20]
                have hx1P := (mem_insert.mp h1).resolve_left hx10
                have hx2P := (mem_insert.mp h2).resolve_left hx20
                by_cases hx1b : x₁ = eb
                · have hx2b : x₂ ≠ eb := hx1b ▸ hne.symm
                  rw [if_pos hx1b, if_neg hx2b]; exact (hcheck_γ x₂ hx2P hx2b (hx1b ▸ hint)).symm
                · by_cases hx2b : x₂ = eb
                  · rw [if_neg hx1b, if_pos hx2b]; exact hcheck_γ x₁ hx1P hx1b (by rw [inter_comm]; exact hx2b ▸ hint)
                  · rw [if_neg hx1b, if_neg hx2b]; exact hVp x₁ hx1P x₂ hx2P hne hint
        -- Now split on whether {qb, w0} ∈ P!
        by_cases hbw0 : ({qb, w0} : Block13) ∈ P
        · -- Case 2: {qb, w0} ∈ P, let cw = col1 {qb, w0}
          let cw : Fin 7 := col1 {qb, w0}
          have hused_w0 : used w0 = {cw} := by
            rw [husedW_eq w0 hw0W, if_neg he0nP, if_pos hbw0, empty_union]
          have hfreeA_sub : freeA ⊆ insert cw (Forb w0) := fun c hc => by
            by_contra hnot
            have hcn_cw : c ≠ cw := fun h => hnot (h ▸ mem_insert_self _ _)
            have hcn_F0 : c ∉ Forb w0 := fun h => hnot (mem_insert_of_mem h)
            have hc_fw0 : c ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcn_F0⟩, by rw [hused_w0, mem_singleton]; exact hcn_cw⟩
            exact notMem_empty c (hdir ▸ mem_inter.mpr ⟨hc, hc_fw0⟩)
          -- Subcase 2a: ∃ c ∈ (Ava \ Forb w0).erase cw
          by_cases hex_c : ((Ava \ Forb w0).erase cw).Nonempty
          · obtain ⟨c, hc⟩ := hex_c
            have hccw : c ≠ cw := (mem_erase.mp hc).1
            have hcA : c ∈ Ava := (mem_sdiff.mp (mem_of_mem_erase hc)).1
            have hcnF0 : c ∉ Forb w0 := (mem_sdiff.mp (mem_of_mem_erase hc)).2
            have hc_fw0 : c ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcnF0⟩, by rw [hused_w0, mem_singleton]; exact hccw⟩
            have hc_usedA : c ∈ used qa := by
              by_contra hnot
              exact notMem_empty c (hdir ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨hcA, hnot⟩, hc_fw0⟩)
            obtain ⟨e1, he1f, hcol_e1⟩ := mem_image.mp hc_usedA
            obtain ⟨he1P, hqa_e1⟩ := mem_filter.mp he1f
            obtain ⟨w', hw'W, h1 | h2⟩ := hH' e1 (hPsub he1P)
            · subst h1
              have hw'ne : w' ≠ w0 := fun h => he0nP (h ▸ he1P)
              by_cases h1a : (freeA ∩ freeW w').Nonempty
              · obtain ⟨d, hd⟩ := h1a; exact h1step_a w' hw'W he1P (hcol_e1 ▸ hc_fw0) d hd
              rw [not_nonempty_iff_eq_empty] at h1a
              -- Then freeA ⊆ Forb w' ∪ used w', and c ∉ freeA!
              by_cases hbw' : ({qb, w'} : Block13) ∈ P
              · let d' : Fin 7 := col1 {qb, w'}
                have hused_w' : used w' = {c, d'} := by
                  rw [husedW_eq w' hw'W, if_pos he1P, if_pos hbw', hcol_e1]; ext x; simp only [mem_union, mem_insert, mem_singleton]; rfl
                have hfreeA_sub' : freeA ⊆ insert d' (Forb w') := fun x hx => by
                  by_contra hnot
                  have hx_ne_c : x ≠ c := fun h => (mem_sdiff.mp hx).2 (h ▸ hc_usedA)
                  have hx_ne_d' : x ≠ d' := fun h => hnot (h ▸ mem_insert_self _ _)
                  have hxnF' : x ∉ Forb w' := fun h => hnot (mem_insert_of_mem h)
                  have hx_fw' : x ∈ freeW w' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, by
                    rw [hused_w']; simp [hx_ne_c, hx_ne_d']⟩
                  exact notMem_empty x (h1a ▸ mem_inter.mpr ⟨hx, hx_fw'⟩)
                -- Must have cw ∈ freeA AND d' ∈ freeA (else |Forb w0 ∩ Forb w'| ≥ 2!)
                have hsub_int : (freeA.erase cw).erase d' ⊆ Forb w0 ∩ Forb w' := fun x hx => by
                  have hxd' : x ≠ d' := (mem_erase.mp hx).1
                  have hxcw : x ≠ cw := (mem_erase.mp (mem_of_mem_erase hx)).1
                  have hxA : x ∈ freeA := mem_of_mem_erase (mem_of_mem_erase hx)
                  exact mem_inter.mpr ⟨(mem_insert.mp (hfreeA_sub hxA)).resolve_left hxcw,
                    (mem_insert.mp (hfreeA_sub' hxA)).resolve_left hxd'⟩
                have hle1 : ((freeA.erase cw).erase d').card ≤ 1 :=
                  (card_le_card hsub_int).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
                have hcw_fA : cw ∈ freeA := by
                  by_contra hnot
                  have h1 : freeA.erase cw = freeA := erase_eq_of_notMem hnot
                  rw [h1] at hle1
                  have h2 : freeA.card - 1 ≤ (freeA.erase d').card := by
                    by_cases hd : d' ∈ freeA
                    · rw [card_erase_of_mem hd]
                    · rw [erase_eq_of_notMem hd]; omega
                  omega
                have hd'_fA : d' ∈ freeA := by
                  by_contra hnot
                  have h1 : (freeA.erase cw).erase d' = freeA.erase cw :=
                    erase_eq_of_notMem fun h => hnot (mem_of_mem_erase h)
                  rw [h1, card_erase_of_mem hcw_fA] at hle1; omega
                -- Try 1-step recolor on {qb, w0}!
                by_cases h1b : (freeB ∩ freeW w0).Nonempty
                · obtain ⟨γ, hγ⟩ := h1b; exact h1step_b hbw0 hcw_fA γ hγ
                rw [not_nonempty_iff_eq_empty] at h1b
                -- So freeB ⊆ Forb w0!
                have hfreeB_sub0 : freeB ⊆ Forb w0 := fun x hx => by
                  by_contra hxnF0
                  have hx_ne_cw : x ≠ cw := fun h => (mem_sdiff.mp hx).2
                    (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨hbw0, mem_insert_self _ _⟩))
                  have hx_fw0 : x ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF0⟩, by
                    rw [hused_w0, mem_singleton]; exact hx_ne_cw⟩
                  exact notMem_empty x (h1b ▸ mem_inter.mpr ⟨hx, hx_fw0⟩)
                -- Try 2-step recolor on {qb, w'} -> γ ∈ freeB ∩ freeW w', {qa, w'} -> d', {qa, w0} -> c!
                by_cases h2b : (freeB ∩ freeW w').Nonempty
                · obtain ⟨γ, hγ⟩ := h2b
                  let e1' : Block13 := {qa, w'}
                  let eb' : Block13 := {qb, w'}
                  have he1'0 : e1' ≠ e0 := fun h => hw'ne (hpair_inj_a w' hw'W w0 hw0W h)
                  have heb'0 : eb' ≠ e0 := (hpair_ne_ab w0 hw0W w' hw'W).symm
                  have heb'1 : eb' ≠ e1' := (hpair_ne_ab w' hw'W w' hw'W).symm
                  have hγB : γ ∈ Avb := (mem_sdiff.mp (mem_inter.mp hγ).1).1
                  have hγnB : γ ∉ used qb := (mem_sdiff.mp (mem_inter.mp hγ).1).2
                  have hγnF' : γ ∉ Forb w' := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hγ).2).1).2
                  have hγnW' : γ ∉ used w' := (mem_sdiff.mp (mem_inter.mp hγ).2).2
                  have hd'A : d' ∈ Ava := (mem_sdiff.mp hd'_fA).1
                  have hd'nA : d' ∉ used qa := (mem_sdiff.mp hd'_fA).2
                  have hd'nF' : d' ∉ Forb w' := (mem_sdiff.mp (hVb w' hw'W hbw')).2
                  have hcnW0 : c ∉ used w0 := (mem_sdiff.mp hc_fw0).2
                  have hcd' : c ≠ d' := fun h => hd'nA (h ▸ hc_usedA)
                  have hcγ : c ≠ γ := fun h => hγnW' (h ▸ hcol_e1 ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨he1P, mem_insert_of_mem (mem_singleton_self _)⟩))
                  have hd'γ : d' ≠ γ := fun h => hγnB (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨hbw', mem_insert_self _ _⟩))
                  let col' : Block13 → Fin 7 := fun e => if e = e0 then c else if e = e1' then d' else if e = eb' then γ else col1 e
                  refine ⟨col', fun w hwW he => ?_, fun w hwW he => ?_, fun x₁ h1 x₂ h2 hne hint => ?_⟩
                  · dsimp only [col']; split_ifs with h1 h2 h3
                    · have hweq := hpair_inj_a w hwW w0 hw0W h1; subst hweq; exact mem_sdiff.mpr ⟨hcA, hcnF0⟩
                    · have hweq := hpair_inj_a w hwW w' hw'W h2; subst hweq; exact mem_sdiff.mpr ⟨hd'A, hd'nF'⟩
                    · exact absurd h3 (hpair_ne_ab w hwW w' hw'W)
                    · exact hVa w hwW ((mem_insert.mp he).resolve_left h1)
                  · dsimp only [col']
                    have hn0 : ({qb, w} : Block13) ≠ e0 := (hpair_ne_ab w0 hw0W w hwW).symm
                    have hn1 : ({qb, w} : Block13) ≠ e1' := (hpair_ne_ab w' hw'W w hwW).symm
                    rw [if_neg hn0, if_neg hn1]; split_ifs with h3
                    · have hweq := hpair_inj_b w hwW w' hw'W h3; subst hweq; exact mem_sdiff.mpr ⟨hγB, hγnF'⟩
                    · exact hVb w hwW ((mem_insert.mp he).resolve_left hn0)
                  · dsimp only [col']
                    have hchk_c : ∀ e ∈ P, e ≠ e1' → e ≠ eb' → (e0 ∩ e).Nonempty → col1 e ≠ c := fun e heP hne1 _ hint' hce => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [e0] using (mem_inter.mp hx).1 : x = qa ∨ x = w0) with rfl | rfl
                      · exact hVp e heP e1' he1P hne1 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_self _ _⟩⟩ (hce.trans hcol_e1.symm)
                      · exact hcnW0 (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                    have hchk_d' : ∀ e ∈ P, e ≠ e1' → e ≠ eb' → (e1' ∩ e).Nonempty → col1 e ≠ d' := fun e heP _ hneb hint' hde => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [e1'] using (mem_inter.mp hx).1 : x = qa ∨ x = w') with rfl | rfl
                      · exact hd'nA (hde ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                      · exact hVp e heP eb' hbw' hneb ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩ hde
                    have hchk_γ : ∀ e ∈ P, e ≠ e1' → e ≠ eb' → (eb' ∩ e).Nonempty → col1 e ≠ γ := fun e heP _ _ hint' hγe => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [eb'] using (mem_inter.mp hx).1 : x = qb ∨ x = w') with rfl | rfl
                      · exact hγnB (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                      · exact hγnW' (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                    by_cases hx10 : x₁ = e0
                    · have hx20 : x₂ ≠ e0 := hx10 ▸ hne.symm
                      rw [if_pos hx10, if_neg hx20]
                      by_cases hx21 : x₂ = e1'
                      · rw [if_pos hx21]; exact hcd'
                      · by_cases hx2b : x₂ = eb'
                        · rw [if_neg hx21, if_pos hx2b]; exact hcγ
                        · rw [if_neg hx21, if_neg hx2b]; exact (hchk_c x₂ ((mem_insert.mp h2).resolve_left hx20) hx21 hx2b (hx10 ▸ hint)).symm
                    · by_cases hx20 : x₂ = e0
                      · rw [if_neg hx10, if_pos hx20]
                        by_cases hx11 : x₁ = e1'
                        · rw [if_pos hx11]; exact hcd'.symm
                        · by_cases hx1b : x₁ = eb'
                          · rw [if_neg hx11, if_pos hx1b]; exact hcγ.symm
                          · rw [if_neg hx11, if_neg hx1b]; exact hchk_c x₁ ((mem_insert.mp h1).resolve_left hx10) hx11 hx1b (by rw [inter_comm]; exact hx20 ▸ hint)
                      · rw [if_neg hx10, if_neg hx20]
                        have hx1P := (mem_insert.mp h1).resolve_left hx10
                        have hx2P := (mem_insert.mp h2).resolve_left hx20
                        by_cases hx11 : x₁ = e1'
                        · have hx21 : x₂ ≠ e1' := hx11 ▸ hne.symm
                          rw [if_pos hx11, if_neg hx21]
                          by_cases hx2b : x₂ = eb'
                          · rw [if_pos hx2b]; exact hd'γ
                          · rw [if_neg hx2b]; exact (hchk_d' x₂ hx2P hx21 hx2b (hx11 ▸ hint)).symm
                        · by_cases hx21 : x₂ = e1'
                          · rw [if_neg hx11, if_pos hx21]
                            by_cases hx1b : x₁ = eb'
                            · rw [if_pos hx1b]; exact hd'γ.symm
                            · rw [if_neg hx1b]; exact hchk_d' x₁ hx1P hx11 hx1b (by rw [inter_comm]; exact hx21 ▸ hint)
                          · rw [if_neg hx11, if_neg hx21]
                            by_cases hx1b : x₁ = eb'
                            · have hx2b : x₂ ≠ eb' := hx1b ▸ hne.symm
                              rw [if_pos hx1b, if_neg hx2b]; exact (hchk_γ x₂ hx2P hx21 hx2b (hx1b ▸ hint)).symm
                            · by_cases hx2b : x₂ = eb'
                              · rw [if_neg hx1b, if_pos hx2b]; exact hchk_γ x₁ hx1P hx11 hx1b (by rw [inter_comm]; exact hx2b ▸ hint)
                              · rw [if_neg hx1b, if_neg hx2b]; exact hVp x₁ hx1P x₂ hx2P hne hint
                -- Otherwise freeB ∩ freeW w' = ∅ -> freeB ⊆ Forb w0 ∩ Forb w', contradiction with |Forb w0 ∩ Forb w'| ≤ 1!
                rw [not_nonempty_iff_eq_empty] at h2b
                have hfreeB_sub' : freeB ⊆ Forb w' := fun x hx => by
                  by_contra hxnF'
                  have hx_ne_d' : x ≠ d' := fun h => (mem_sdiff.mp hx).2
                    (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨hbw', mem_insert_self _ _⟩))
                  have hx_ne_c : x ≠ c := fun h => hcnF0 (h ▸ hfreeB_sub0 hx)
                  have hx_fw' : x ∈ freeW w' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, by
                    rw [hused_w']; simp [hx_ne_c, hx_ne_d']⟩
                  exact notMem_empty x (h2b ▸ mem_inter.mpr ⟨hx, hx_fw'⟩)
                have hsub : freeB ⊆ Forb w0 ∩ Forb w' := fun x hx => mem_inter.mpr ⟨hfreeB_sub0 hx, hfreeB_sub' hx⟩
                have hle1' := (card_le_card hsub).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
                omega
              · -- {qb, w'} ∉ P: freeA \ {cw} ⊆ Forb w0 ∩ Forb w' (size ≥ 2), contradiction!
                have hused_w' : used w' = {c} := by
                  rw [husedW_eq w' hw'W, if_pos he1P, if_neg hbw', union_empty, hcol_e1]
                have hfreeA_sub' : freeA ⊆ Forb w' := fun x hx => by
                  by_contra hxnF'
                  have hx_ne_c : x ≠ c := fun h => (mem_sdiff.mp hx).2 (h ▸ hc_usedA)
                  have hx_fw' : x ∈ freeW w' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, by
                    rw [hused_w', mem_singleton]; exact hx_ne_c⟩
                  exact notMem_empty x (h1a ▸ mem_inter.mpr ⟨hx, hx_fw'⟩)
                have hsub : freeA.erase cw ⊆ Forb w0 ∩ Forb w' := fun x hx =>
                  mem_inter.mpr ⟨(mem_insert.mp (hfreeA_sub (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1,
                    hfreeA_sub' (mem_of_mem_erase hx)⟩
                have hle1 := (card_le_card hsub).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
                have hge2 : freeA.card - 1 ≤ (freeA.erase cw).card := by
                  by_cases hc : cw ∈ freeA
                  · rw [card_erase_of_mem hc]
                  · rw [erase_eq_of_notMem hc]; omega
                omega
            · exfalso
              have : qa ∈ ({qb, w'} : Block13) := h2 ▸ hqa_e1
              rcases (by simpa using this : qa = qb ∨ qa = w') with h | h
              · exact hqab h
              · exact hqaW (h ▸ hw'W)
          · -- Subcase 2b: Ava \ Forb w0 = {cw} (and by hcw_free, cw ∉ used qa -> cw ∈ freeA!)
            rw [not_nonempty_iff_eq_empty] at hex_c
            have hL_eq : Ava \ Forb w0 = {cw} := by
              obtain ⟨x, hx⟩ := card_pos.mp (by have := hL1a w0 hw0W he0H; omega : 0 < (Ava \ Forb w0).card)
              have hx_eq : x = cw := by
                by_contra hne
                exact notMem_empty x (hex_c ▸ mem_erase.mpr ⟨hne, hx⟩)
              ext y; simp only [mem_singleton]
              constructor
              · intro hy; by_contra hne; exact notMem_empty y (hex_c ▸ mem_erase.mpr ⟨hne, hy⟩)
              · rintro rfl; exact hx_eq ▸ hx
            have hcw_A : cw ∈ Ava := (mem_sdiff.mp (hL_eq ▸ mem_singleton_self cw)).1
            have hcw_nA : cw ∉ used qa := hcw_free cw hbw0 hL_eq rfl
            have hcw_fA : cw ∈ freeA := mem_sdiff.mpr ⟨hcw_A, hcw_nA⟩
            -- Try 1-step recolor at qb on {qb, w0}!
            by_cases h1b : (freeB ∩ freeW w0).Nonempty
            · obtain ⟨γ, hγ⟩ := h1b; exact h1step_b hbw0 hcw_fA γ hγ
            rw [not_nonempty_iff_eq_empty] at h1b
            have hfreeB_sub0 : freeB ⊆ Forb w0 := fun x hx => by
              by_contra hxnF0
              have hx_ne_cw : x ≠ cw := fun h => (mem_sdiff.mp hx).2
                (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨hbw0, mem_insert_self _ _⟩))
              have hx_fw0 : x ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF0⟩, by
                rw [hused_w0, mem_singleton]; exact hx_ne_cw⟩
              exact notMem_empty x (h1b ▸ mem_inter.mpr ⟨hx, hx_fw0⟩)
            -- By hL2ab, ∃ c2 ∈ (Avb \ Forb w0).erase cw!
            have hex_c2 : ((Avb \ Forb w0).erase cw).Nonempty := by
              have h2 := hL2ab w0 hw0W he0H (hPsub hbw0)
              rw [hL_eq] at h2
              have hsub : {cw} ∪ (Avb \ Forb w0) ⊆ insert cw ((Avb \ Forb w0).erase cw) := fun x hx => by
                rcases mem_union.mp hx with h1 | h2'
                · exact mem_insert.mpr (Or.inl (mem_singleton.mp h1))
                · by_cases hxc : x = cw
                  · exact mem_insert.mpr (Or.inl hxc)
                  · exact mem_insert_of_mem (mem_erase.mpr ⟨hxc, h2'⟩)
              have hc := card_le_card hsub
              have hci := card_insert_le cw ((Avb \ Forb w0).erase cw)
              exact card_pos.mp (by omega)
            obtain ⟨c2, hc2⟩ := hex_c2
            have hc2_ne_cw : c2 ≠ cw := (mem_erase.mp hc2).1
            have hc2_B : c2 ∈ Avb := (mem_sdiff.mp (mem_of_mem_erase hc2)).1
            have hc2_nF0 : c2 ∉ Forb w0 := (mem_sdiff.mp (mem_of_mem_erase hc2)).2
            have hc2_fw0 : c2 ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc2_nF0⟩, by
              rw [hused_w0, mem_singleton]; exact hc2_ne_cw⟩
            have hc2_usedB : c2 ∈ used qb := by
              by_contra hnot
              exact notMem_empty c2 (h1b ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨hc2_B, hnot⟩, hc2_fw0⟩)
            obtain ⟨eb', heb'f, hcol_eb'⟩ := mem_image.mp hc2_usedB
            obtain ⟨heb'P, hqb_eb'⟩ := mem_filter.mp heb'f
            obtain ⟨w', hw'W, h1 | h2⟩ := hH' eb' (hPsub heb'P)
            · exfalso
              have : qb ∈ ({qa, w'} : Block13) := h1 ▸ hqb_eb'
              rcases (by simpa using this : qb = qa ∨ qb = w') with h | h
              · exact hqab h.symm
              · exact hqbW (h ▸ hw'W)
            · subst h2
              have hw'ne : w' ≠ w0 := fun h => hc2_ne_cw (hcol_eb' ▸ (h ▸ rfl))
              -- Try 2-step recolor: {qb, w'} : c2 -> γ ∈ freeB ∩ freeW w', {qb, w0} : cw -> c2, {qa, w0} -> cw!
              by_cases h2b : (freeB ∩ freeW w').Nonempty
              · obtain ⟨γ, hγ⟩ := h2b
                let eb0 : Block13 := {qb, w0}
                let eb1 : Block13 := {qb, w'}
                have heb0_ne0 : eb0 ≠ e0 := (hpair_ne_ab w0 hw0W w0 hw0W).symm
                have heb1_ne0 : eb1 ≠ e0 := (hpair_ne_ab w0 hw0W w' hw'W).symm
                have heb1_neb0 : eb1 ≠ eb0 := fun h => hw'ne (hpair_inj_b w' hw'W w0 hw0W h)
                have hγB : γ ∈ Avb := (mem_sdiff.mp (mem_inter.mp hγ).1).1
                have hγnB : γ ∉ used qb := (mem_sdiff.mp (mem_inter.mp hγ).1).2
                have hγnF' : γ ∉ Forb w' := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hγ).2).1).2
                have hγnW' : γ ∉ used w' := (mem_sdiff.mp (mem_inter.mp hγ).2).2
                have hcwnF0 : cw ∉ Forb w0 := (mem_sdiff.mp (hVb w0 hw0W hbw0)).2
                have hcwγ : cw ≠ γ := fun h => hγnB (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨hbw0, mem_insert_self _ _⟩))
                have hc2γ : c2 ≠ γ := fun h => hγnB (h ▸ hc2_usedB)
                let col' : Block13 → Fin 7 := fun e => if e = e0 then cw else if e = eb0 then c2 else if e = eb1 then γ else col1 e
                refine ⟨col', fun w hwW he => ?_, fun w hwW he => ?_, fun x₁ h1 x₂ h2 hne hint => ?_⟩
                · dsimp only [col']; split_ifs with h1 h2 h3
                  · have hweq := hpair_inj_a w hwW w0 hw0W h1; subst hweq; exact mem_sdiff.mpr ⟨hcw_A, hcwnF0⟩
                  · exact absurd h2 (hpair_ne_ab w hwW w0 hw0W)
                  · exact absurd h3 (hpair_ne_ab w hwW w' hw'W)
                  · exact hVa w hwW ((mem_insert.mp he).resolve_left h1)
                · dsimp only [col']
                  have hn0 : ({qb, w} : Block13) ≠ e0 := (hpair_ne_ab w0 hw0W w hwW).symm
                  rw [if_neg hn0]; split_ifs with h2 h3
                  · have hweq := hpair_inj_b w hwW w0 hw0W h2; subst hweq; exact mem_sdiff.mpr ⟨hc2_B, hc2_nF0⟩
                  · have hweq := hpair_inj_b w hwW w' hw'W h3; subst hweq; exact mem_sdiff.mpr ⟨hγB, hγnF'⟩
                  · exact hVb w hwW ((mem_insert.mp he).resolve_left hn0)
                · dsimp only [col']
                  have hchk_cw : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → (e0 ∩ e).Nonempty → col1 e ≠ cw := fun e heP hneb0 _ hint' hce => by
                    obtain ⟨x, hx⟩ := hint'
                    rcases (by simpa [e0] using (mem_inter.mp hx).1 : x = qa ∨ x = w0) with rfl | rfl
                    · exact hcw_nA (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                    · exact hVp e heP eb0 hbw0 hneb0 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩ hce
                  have hchk_c2 : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → (eb0 ∩ e).Nonempty → col1 e ≠ c2 := fun e heP _ hneb1 hint' hce => by
                    obtain ⟨x, hx⟩ := hint'
                    rcases (by simpa [eb0] using (mem_inter.mp hx).1 : x = qb ∨ x = w0) with rfl | rfl
                    · exact hVp e heP eb1 heb'P hneb1 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_self _ _⟩⟩ (hce.trans hcol_eb'.symm)
                    · exact (mem_sdiff.mp hc2_fw0).2 (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                  have hchk_γ : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → (eb1 ∩ e).Nonempty → col1 e ≠ γ := fun e heP _ _ hint' hγe => by
                    obtain ⟨x, hx⟩ := hint'
                    rcases (by simpa [eb1] using (mem_inter.mp hx).1 : x = qb ∨ x = w') with rfl | rfl
                    · exact hγnB (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                    · exact hγnW' (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                  by_cases hx10 : x₁ = e0
                  · have hx20 : x₂ ≠ e0 := hx10 ▸ hne.symm
                    rw [if_pos hx10, if_neg hx20]
                    by_cases hx2b0 : x₂ = eb0
                    · rw [if_pos hx2b0]; exact hc2_ne_cw.symm
                    · by_cases hx2b1 : x₂ = eb1
                      · rw [if_neg hx2b0, if_pos hx2b1]; exact hcwγ
                      · rw [if_neg hx2b0, if_neg hx2b1]; exact (hchk_cw x₂ ((mem_insert.mp h2).resolve_left hx20) hx2b0 hx2b1 (hx10 ▸ hint)).symm
                  · by_cases hx20 : x₂ = e0
                    · rw [if_neg hx10, if_pos hx20]
                      by_cases hx1b0 : x₁ = eb0
                      · rw [if_pos hx1b0]; exact hc2_ne_cw
                      · by_cases hx1b1 : x₁ = eb1
                        · rw [if_neg hx1b0, if_pos hx1b1]; exact hcwγ.symm
                        · rw [if_neg hx1b0, if_neg hx1b1]; exact hchk_cw x₁ ((mem_insert.mp h1).resolve_left hx10) hx1b0 hx1b1 (by rw [inter_comm]; exact hx20 ▸ hint)
                    · rw [if_neg hx10, if_neg hx20]
                      have hx1P := (mem_insert.mp h1).resolve_left hx10
                      have hx2P := (mem_insert.mp h2).resolve_left hx20
                      by_cases hx1b0 : x₁ = eb0
                      · have hx2b0 : x₂ ≠ eb0 := hx1b0 ▸ hne.symm
                        rw [if_pos hx1b0, if_neg hx2b0]
                        by_cases hx2b1 : x₂ = eb1
                        · rw [if_pos hx2b1]; exact hc2γ
                        · rw [if_neg hx2b1]; exact (hchk_c2 x₂ hx2P hx2b0 hx2b1 (hx1b0 ▸ hint)).symm
                      · by_cases hx2b0 : x₂ = eb0
                        · rw [if_neg hx1b0, if_pos hx2b0]
                          by_cases hx1b1 : x₁ = eb1
                          · rw [if_pos hx1b1]; exact hc2γ.symm
                          · rw [if_neg hx1b1]; exact hchk_c2 x₁ hx1P hx1b0 hx1b1 (by rw [inter_comm]; exact hx2b0 ▸ hint)
                        · rw [if_neg hx1b0, if_neg hx2b0]
                          by_cases hx1b1 : x₁ = eb1
                          · have hx2b1 : x₂ ≠ eb1 := hx1b1 ▸ hne.symm
                            rw [if_pos hx1b1, if_neg hx2b1]; exact (hchk_γ x₂ hx2P hx2b0 hx2b1 (hx1b1 ▸ hint)).symm
                          · by_cases hx2b1 : x₂ = eb1
                            · rw [if_neg hx1b1, if_pos hx2b1]; exact hchk_γ x₁ hx1P hx1b0 hx1b1 (by rw [inter_comm]; exact hx2b1 ▸ hint)
                            · rw [if_neg hx1b1, if_neg hx2b1]; exact hVp x₁ hx1P x₂ hx2P hne hint
              -- Otherwise freeB ∩ freeW w' = ∅!
              rw [not_nonempty_iff_eq_empty] at h2b
              by_cases haw' : ({qa, w'} : Block13) ∈ P
              · let d' : Fin 7 := col1 {qa, w'}
                have hused_w' : used w' = {d', c2} := by
                  rw [husedW_eq w' hw'W, if_pos haw', if_pos heb'P, hcol_eb']; ext x; simp only [mem_union, mem_insert, mem_singleton]; rfl
                have hfreeB_sub' : freeB ⊆ insert d' (Forb w') := fun x hx => by
                  by_contra hnot
                  have hx_ne_c2 : x ≠ c2 := fun h => (mem_sdiff.mp hx).2 (h ▸ hc2_usedB)
                  have hx_ne_d' : x ≠ d' := fun h => hnot (h ▸ mem_insert_self _ _)
                  have hxnF' : x ∉ Forb w' := fun h => hnot (mem_insert_of_mem h)
                  have hx_fw' : x ∈ freeW w' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, by
                    rw [hused_w']; simp [hx_ne_d', hx_ne_c2]⟩
                  exact notMem_empty x (h2b ▸ mem_inter.mpr ⟨hx, hx_fw'⟩)
                -- Must have d' ∈ freeB (else freeB ⊆ Forb w0 ∩ Forb w', size ≥ 2, contradiction!)
                have hd'_fB : d' ∈ freeB := by
                  by_contra hnot
                  have hsub : freeB ⊆ Forb w0 ∩ Forb w' := fun x hx =>
                    mem_inter.mpr ⟨hfreeB_sub0 hx, (mem_insert.mp (hfreeB_sub' hx)).resolve_left (fun h => hnot (h ▸ hx))⟩
                  have hle1 := (card_le_card hsub).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
                  omega
                -- Try 3-step recolor with γ ∈ (freeA.erase cw) ∩ freeW w'!
                by_cases h3a : ((freeA.erase cw) ∩ freeW w').Nonempty
                · obtain ⟨γ, hγ⟩ := h3a
                  let eb0 : Block13 := {qb, w0}
                  let eb1 : Block13 := {qb, w'}
                  let ea1 : Block13 := {qa, w'}
                  have hγ_ne_cw : γ ≠ cw := (mem_erase.mp (mem_inter.mp hγ).1).1
                  have hγ_fA : γ ∈ freeA := mem_of_mem_erase (mem_inter.mp hγ).1
                  have hγA : γ ∈ Ava := (mem_sdiff.mp hγ_fA).1
                  have hγnA : γ ∉ used qa := (mem_sdiff.mp hγ_fA).2
                  have hγnF' : γ ∉ Forb w' := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hγ).2).1).2
                  have hγnW' : γ ∉ used w' := (mem_sdiff.mp (mem_inter.mp hγ).2).2
                  have hd'B : d' ∈ Avb := (mem_sdiff.mp hd'_fB).1
                  have hd'nB : d' ∉ used qb := (mem_sdiff.mp hd'_fB).2
                  have hd'nF' : d' ∉ Forb w' := (mem_sdiff.mp (hVa w' hw'W haw')).2
                  have hcwnF0 : cw ∉ Forb w0 := (mem_sdiff.mp (hVb w0 hw0W hbw0)).2
                  have hcwd' : cw ≠ d' := fun h => hcw_nA (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨haw', mem_insert_self _ _⟩))
                  have hc2d' : c2 ≠ d' := fun h => hd'nB (h ▸ hc2_usedB)
                  have hc2γ : c2 ≠ γ := fun h => hγnW' (h ▸ hcol_eb' ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heb'P, mem_insert_of_mem (mem_singleton_self _)⟩))
                  have hd'γ : d' ≠ γ := fun h => hγnA (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨haw', mem_insert_self _ _⟩))
                  let col' : Block13 → Fin 7 := fun e =>
                    if e = e0 then cw else if e = eb0 then c2 else if e = eb1 then d' else if e = ea1 then γ else col1 e
                  refine ⟨col', fun w hwW he => ?_, fun w hwW he => ?_, fun x₁ h1 x₂ h2 hne hint => ?_⟩
                  · dsimp only [col']; split_ifs with h1 h2 h3 h4
                    · have hweq := hpair_inj_a w hwW w0 hw0W h1; subst hweq; exact mem_sdiff.mpr ⟨hcw_A, hcwnF0⟩
                    · exact absurd h2 (hpair_ne_ab w hwW w0 hw0W)
                    · exact absurd h3 (hpair_ne_ab w hwW w' hw'W)
                    · have hweq := hpair_inj_a w hwW w' hw'W h4; subst hweq; exact mem_sdiff.mpr ⟨hγA, hγnF'⟩
                    · exact hVa w hwW ((mem_insert.mp he).resolve_left h1)
                  · dsimp only [col']
                    have hn0 : ({qb, w} : Block13) ≠ e0 := (hpair_ne_ab w0 hw0W w hwW).symm
                    have hn1 : ({qb, w} : Block13) ≠ ea1 := (hpair_ne_ab w' hw'W w hwW).symm
                    rw [if_neg hn0]; split_ifs with h2 h3
                    · have hweq := hpair_inj_b w hwW w0 hw0W h2; subst hweq; exact mem_sdiff.mpr ⟨hc2_B, hc2_nF0⟩
                    · have hweq := hpair_inj_b w hwW w' hw'W h3; subst hweq; exact mem_sdiff.mpr ⟨hd'B, hd'nF'⟩
                    · exact hVb w hwW ((mem_insert.mp he).resolve_left hn0)
                  · dsimp only [col']
                    have hchk_cw : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → e ≠ ea1 → (e0 ∩ e).Nonempty → col1 e ≠ cw := fun e heP hneb0 _ _ hint' hce => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [e0] using (mem_inter.mp hx).1 : x = qa ∨ x = w0) with rfl | rfl
                      · exact hcw_nA (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                      · exact hVp e heP eb0 hbw0 hneb0 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩ hce
                    have hchk_c2 : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → e ≠ ea1 → (eb0 ∩ e).Nonempty → col1 e ≠ c2 := fun e heP _ hneb1 _ hint' hce => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [eb0] using (mem_inter.mp hx).1 : x = qb ∨ x = w0) with rfl | rfl
                      · exact hVp e heP eb1 heb'P hneb1 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_self _ _⟩⟩ (hce.trans hcol_eb'.symm)
                      · exact (mem_sdiff.mp hc2_fw0).2 (hce ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                    have hchk_d' : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → e ≠ ea1 → (eb1 ∩ e).Nonempty → col1 e ≠ d' := fun e heP _ _ hnea1 hint' hde => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [eb1] using (mem_inter.mp hx).1 : x = qb ∨ x = w') with rfl | rfl
                      · exact hd'nB (hde ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                      · exact hVp e heP ea1 haw' hnea1 ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩ hde
                    have hchk_γ : ∀ e ∈ P, e ≠ eb0 → e ≠ eb1 → e ≠ ea1 → (ea1 ∩ e).Nonempty → col1 e ≠ γ := fun e heP _ _ _ hint' hγe => by
                      obtain ⟨x, hx⟩ := hint'
                      rcases (by simpa [ea1] using (mem_inter.mp hx).1 : x = qa ∨ x = w') with rfl | rfl
                      · exact hγnA (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                      · exact hγnW' (hγe ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
                    have hne_all : ∀ x y, x ∈ insert e0 P → y ∈ insert e0 P → x ≠ y → (x ∩ y).Nonempty →
                        (if x = e0 then cw else if x = eb0 then c2 else if x = eb1 then d' else if x = ea1 then γ else col1 x) ≠
                        (if y = e0 then cw else if y = eb0 then c2 else if y = eb1 then d' else if y = ea1 then γ else col1 y) := by
                      intro x y hx hy hxy hxyint
                      split_ifs with hx0 hy0 hyb0 hyb1 hya1 hxb0 hy0' hyb0' hyb1' hya1' hxb1 hy0'' hyb0'' hyb1'' hya1'' hxa1 hy0''' hyb0''' hyb1''' hya1''' hy0'''' hyb0'''' hyb1'''' hya1''''
                      · exact absurd (hx0.trans hy0.symm) hxy
                      · exact hc2_ne_cw.symm
                      · exact hcwd'
                      · exact hγ_ne_cw.symm
                      · exact (hchk_cw y ((mem_insert.mp hy).resolve_left hy0) hyb0 hyb1 hya1 (hx0 ▸ hxyint)).symm
                      · exact hc2_ne_cw
                      · exact absurd (hxb0.trans hyb0'.symm) hxy
                      · exact hc2d'
                      · exact hc2γ
                      · exact (hchk_c2 y ((mem_insert.mp hy).resolve_left hy0') hyb0' hyb1' hya1' (hxb0 ▸ hxyint)).symm
                      · exact hcwd'.symm
                      · exact hc2d'.symm
                      · exact absurd (hxb1.trans hyb1''.symm) hxy
                      · exact hd'γ
                      · exact (hchk_d' y ((mem_insert.mp hy).resolve_left hy0'') hyb0'' hyb1'' hya1'' (hxb1 ▸ hxyint)).symm
                      · exact hγ_ne_cw
                      · exact hc2γ.symm
                      · exact hd'γ.symm
                      · exact absurd (hxa1.trans hya1'''.symm) hxy
                      · exact (hchk_γ y ((mem_insert.mp hy).resolve_left hy0''') hyb0''' hyb1''' hya1''' (hxa1 ▸ hxyint)).symm
                      · exact hchk_cw x ((mem_insert.mp hx).resolve_left hx0) hxb0 hxb1 hxa1 (by rw [inter_comm]; exact hy0'''' ▸ hxyint)
                      · exact hchk_c2 x ((mem_insert.mp hx).resolve_left hx0) hxb0 hxb1 hxa1 (by rw [inter_comm]; exact hyb0'''' ▸ hxyint)
                      · exact hchk_d' x ((mem_insert.mp hx).resolve_left hx0) hxb0 hxb1 hxa1 (by rw [inter_comm]; exact hyb1'''' ▸ hxyint)
                      · exact hchk_γ x ((mem_insert.mp hx).resolve_left hx0) hxb0 hxb1 hxa1 (by rw [inter_comm]; exact hya1'''' ▸ hxyint)
                      · exact hVp x ((mem_insert.mp hx).resolve_left hx0) y ((mem_insert.mp hy).resolve_left hy0'''') hxy hxyint
                    exact hne_all x₁ x₂ h1 h2 hne hint
                -- Otherwise (freeA.erase cw) ∩ freeW w' = ∅ -> freeA.erase cw ⊆ Forb w0 ∩ Forb w' (size ≥ 2), contradiction!
                rw [not_nonempty_iff_eq_empty] at h3a
                have hsub : freeA.erase cw ⊆ Forb w0 ∩ Forb w' := fun x hx => by
                  have hxcw : x ≠ cw := (mem_erase.mp hx).1
                  have hx_fA : x ∈ freeA := mem_of_mem_erase hx
                  have hxF0 : x ∈ Forb w0 := (mem_insert.mp (hfreeA_sub hx_fA)).resolve_left hxcw
                  have hxF' : x ∈ Forb w' := by
                    by_contra hxnF'
                    have hx_ne_d' : x ≠ d' := fun h => (mem_sdiff.mp hx_fA).2
                      (h ▸ mem_image_of_mem col1 (mem_filter.mpr ⟨haw', mem_insert_self _ _⟩))
                    have hx_ne_c2 : x ≠ c2 := fun h => hc2_nF0 (h ▸ hxF0)
                    have hx_fw' : x ∈ freeW w' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, by
                      rw [hused_w']; simp [hx_ne_d', hx_ne_c2]⟩
                    exact notMem_empty x (h3a ▸ mem_inter.mpr ⟨hx, hx_fw'⟩)
                  exact mem_inter.mpr ⟨hxF0, hxF'⟩
                have hle1 := (card_le_card hsub).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
                rw [card_erase_of_mem hcw_fA] at hle1; omega
              · -- {qa, w'} ∉ P: freeB ⊆ Forb w0 ∩ Forb w' (size ≥ 2), contradiction!
                have hused_w' : used w' = {c2} := by
                  rw [husedW_eq w' hw'W, if_neg haw', if_pos heb'P, empty_union, hcol_eb']
                have hfreeB_sub' : freeB ⊆ Forb w' := fun x hx => by
                  by_contra hxnF'
                  have hx_ne_c2 : x ≠ c2 := fun h => (mem_sdiff.mp hx).2 (h ▸ hc2_usedB)
                  have hx_fw' : x ∈ freeW w' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, by
                    rw [hused_w', mem_singleton]; exact hx_ne_c2⟩
                  exact notMem_empty x (h2b ▸ mem_inter.mpr ⟨hx, hx_fw'⟩)
                have hsub : freeB ⊆ Forb w0 ∩ Forb w' := fun x hx => mem_inter.mpr ⟨hfreeB_sub0 hx, hfreeB_sub' hx⟩
                have hle1 := (card_le_card hsub).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
                omega
        · -- Case 1: {qb, w0} ∉ P -> used w0 = ∅, freeW w0 = univ \ Forb w0, freeA ⊆ Forb w0 (size ≥ 3)!
          have hused_w0 : used w0 = ∅ := by
            rw [husedW_eq w0 hw0W, if_neg he0nP, if_neg hbw0, union_empty]
          have hfreeA_sub0 : freeA ⊆ Forb w0 := fun c hc => by
            by_contra hcnF0
            have hc_fw0 : c ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcnF0⟩, by rw [hused_w0]; exact notMem_empty _⟩
            exact notMem_empty c (hdir ▸ mem_inter.mpr ⟨hc, hc_fw0⟩)
          obtain ⟨c, hc⟩ := card_pos.mp (by have := hL1a w0 hw0W he0H; omega : 0 < (Ava \ Forb w0).card)
          have hcA : c ∈ Ava := (mem_sdiff.mp hc).1; have hcnF0 : c ∉ Forb w0 := (mem_sdiff.mp hc).2
          have hc_fw0 : c ∈ freeW w0 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcnF0⟩, by rw [hused_w0]; exact notMem_empty _⟩
          have hc_usedA : c ∈ used qa := by
            by_contra hnot
            exact notMem_empty c (hdir ▸ mem_inter.mpr ⟨mem_sdiff.mpr ⟨hcA, hnot⟩, hc_fw0⟩)
          obtain ⟨e1, he1f, hcol_e1⟩ := mem_image.mp hc_usedA
          obtain ⟨he1P, hqa_e1⟩ := mem_filter.mp he1f
          obtain ⟨w', hw'W, h1 | h2⟩ := hH' e1 (hPsub he1P)
          · subst h1
            have hw'ne : w' ≠ w0 := fun h => he0nP (h ▸ he1P)
            by_cases h1a : (freeA ∩ freeW w').Nonempty
            · obtain ⟨d, hd⟩ := h1a; exact h1step_a w' hw'W he1P (hcol_e1 ▸ hc_fw0) d hd
            rw [not_nonempty_iff_eq_empty] at h1a
            -- freeA \ {col1 {qb, w'}} ⊆ Forb w0 ∩ Forb w' (size ≥ 2), contradiction!
            have hle1 : ((freeA.erase (col1 {qb, w'})).card) ≤ 1 := by
              refine (card_le_card (show freeA.erase (col1 {qb, w'}) ⊆ Forb w0 ∩ Forb w' from fun x hx => ?_)).trans
                (hinter1 w0 hw0W w' hw'W hw'ne.symm)
              have hx_fA : x ∈ freeA := mem_of_mem_erase hx
              have hx_ne_d : x ≠ col1 {qb, w'} := (mem_erase.mp hx).1
              have hx_ne_c : x ≠ c := fun h => (mem_sdiff.mp hx_fA).2 (h ▸ hc_usedA)
              refine mem_inter.mpr ⟨hfreeA_sub0 hx_fA, ?_⟩
              by_contra hxnF'
              have hxnW' : x ∉ used w' := by
                rw [husedW_eq w' hw'W, if_pos he1P, hcol_e1]
                intro hmem
                rcases mem_union.mp hmem with h1' | h2'
                · exact hx_ne_c (mem_singleton.mp h1')
                · split_ifs at h2' with hbw'
                  · exact hx_ne_d (mem_singleton.mp h2')
                  · exact notMem_empty _ h2'
              exact notMem_empty x (h1a ▸ mem_inter.mpr ⟨hx_fA, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, hxnW'⟩⟩)
            have hge2 : freeA.card - 1 ≤ (freeA.erase (col1 {qb, w'})).card := by
              by_cases hd : col1 {qb, w'} ∈ freeA
              · rw [card_erase_of_mem hd]
              · rw [erase_eq_of_notMem hd]; omega
            omega
          · exfalso
            have : qa ∈ ({qb, w'} : Block13) := h2 ▸ hqa_e1
            rcases (by simpa using this : qa = qb ∨ qa = w') with h | h
            · exact hqab h
            · exact hqaW (h ▸ hw'W)
      -- Now apply hcore to P, col (first doing the 1-step swap if {qb, w0} ∈ P, Ava \ Forb w0 = {cw}, and cw ∈ used qa)!
      by_cases hbad : ∃ cw, ({qb, w0} : Block13) ∈ P ∧ Ava \ Forb w0 = {cw} ∧ col {qb, w0} = cw ∧
          cw ∈ (P.filter fun e => qa ∈ e).image col
      · obtain ⟨cw, hbw0, hL_eq, hcol_bw0, hcw_usedA⟩ := hbad
        -- Recolor {qa, w'} (with col = cw) to γ ∈ freeA ∩ freeW w' (guaranteed nonempty since freeA = Forb w0 of size 3!)
        let used (u : Fin 13) : Finset (Fin 7) := (P.filter fun e => u ∈ e).image col
        let freeA : Finset (Fin 7) := Ava \ used qa
        let freeW (w : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb w) \ used w
        have husedA_lt : (used qa).card + 1 ≤ (H.filter fun e => qa ∈ e).card := by
          have hsub : P.filter (fun e => qa ∈ e) ⊆ (H.filter fun e => qa ∈ e).erase {qa, w0} := fun e he =>
            mem_erase.mpr ⟨fun h => he0nP (h ▸ (mem_filter.mp he).1), mem_filter.mpr ⟨hPsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩⟩
          have h1 := (card_image_le (f := col)).trans (card_le_card hsub)
          have hmem : ({qa, w0} : Block13) ∈ H.filter fun e => qa ∈ e := mem_filter.mpr ⟨he0H, mem_insert_self _ _⟩
          rw [card_erase_of_mem hmem] at h1
          have hpos : 1 ≤ (H.filter fun e => qa ∈ e).card := card_pos.mpr ⟨{qa, w0}, hmem⟩
          dsimp only [used]; omega
        have husedA_sub : used qa ⊆ Ava := fun c hc => by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hc
          obtain ⟨heP, hqa_e⟩ := mem_filter.mp he
          obtain ⟨w, hwW, rfl | rfl⟩ := hH' e (hPsub heP)
          · exact (mem_sdiff.mp (hVa w hwW heP)).1
          · exfalso
            rcases (by simpa using hqa_e : qa = qb ∨ qa = w) with h | h
            · exact hqab h
            · exact hqaW (h ▸ hwW)
        have hfreeA_ge3 : 3 ≤ freeA.card := by rw [card_sdiff_of_subset husedA_sub]; omega
        have hfreeA_sub0 : freeA ⊆ Forb w0 := fun x hx => by
          by_contra hxnF0
          have hx_in : x ∈ Ava \ Forb w0 := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hxnF0⟩
          rw [hL_eq, mem_singleton] at hx_in
          exact (mem_sdiff.mp hx).2 (hx_in ▸ hcw_usedA)
        obtain ⟨e1, he1f, hcol_e1⟩ := mem_image.mp hcw_usedA
        obtain ⟨he1P, hqa_e1⟩ := mem_filter.mp he1f
        obtain ⟨w', hw'W, h1 | h2⟩ := hH' e1 (hPsub he1P)
        · subst h1
          have hw'ne : w' ≠ w0 := fun h => he0nP (h ▸ he1P)
          have husedW_eq : used w' = (if ({qa, w'} : Block13) ∈ P then {col {qa, w'}} else ∅) ∪
              (if ({qb, w'} : Block13) ∈ P then {col {qb, w'}} else ∅) := by
            ext c; simp only [used, mem_image, mem_filter, mem_union]
            constructor
            · rintro ⟨e, ⟨heP, hwe⟩, rfl⟩
              obtain ⟨w'', hw''W, rfl | rfl⟩ := hH' e (hPsub heP)
              · have hww : w' = w'' := by
                  rcases (by simpa using hwe : w' = qa ∨ w' = w'') with h | h
                  · exact absurd (h ▸ hw'W) hqaW
                  · exact h
                subst hww; left; rw [if_pos heP]; exact mem_singleton_self _
              · have hww : w' = w'' := by
                  rcases (by simpa using hwe : w' = qb ∨ w' = w'') with h | h
                  · exact absurd (h ▸ hw'W) hqbW
                  · exact h
                subst hww; right; rw [if_pos heP]; exact mem_singleton_self _
            · rintro (h | h)
              · rw [if_pos he1P] at h
                rw [mem_singleton.mp h]; exact ⟨{qa, w'}, ⟨he1P, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩
              · split_ifs at h with hp
                · rw [mem_singleton.mp h]; exact ⟨{qb, w'}, ⟨hp, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩
                · exact absurd h (notMem_empty _)
          have hex_γ : (freeA ∩ freeW w').Nonempty := by
            by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
            have hsub : freeA.erase (col {qb, w'}) ⊆ Forb w0 ∩ Forb w' := fun x hx => by
              have hx_fA : x ∈ freeA := mem_of_mem_erase hx
              have hx_ne_d : x ≠ col {qb, w'} := (mem_erase.mp hx).1
              have hx_ne_cw : x ≠ cw := fun h => (mem_sdiff.mp hx_fA).2 (h ▸ hcw_usedA)
              refine mem_inter.mpr ⟨hfreeA_sub0 hx_fA, ?_⟩
              by_contra hxnF'
              have hxnW' : x ∉ used w' := by
                rw [husedW_eq, if_pos he1P, hcol_e1]
                intro hmem
                rcases mem_union.mp hmem with h1' | h2'
                · exact hx_ne_cw (mem_singleton.mp h1')
                · split_ifs at h2' with hbw'
                  · exact hx_ne_d (mem_singleton.mp h2')
                  · exact notMem_empty _ h2'
              exact notMem_empty x (hempty ▸ mem_inter.mpr ⟨hx_fA, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxnF'⟩, hxnW'⟩⟩)
            have hle1 := (card_le_card hsub).trans (hinter1 w0 hw0W w' hw'W hw'ne.symm)
            have hge2 : freeA.card - 1 ≤ (freeA.erase (col {qb, w'})).card := by
              by_cases hd : col {qb, w'} ∈ freeA
              · rw [card_erase_of_mem hd]
              · rw [erase_eq_of_notMem hd]; omega
            omega
          obtain ⟨γ, hγ⟩ := hex_γ
          let col1 : Block13 → Fin 7 := fun e => if e = {qa, w'} then γ else col e
          have hγA : γ ∈ Ava := (mem_sdiff.mp (mem_inter.mp hγ).1).1
          have hγnA : γ ∉ used qa := (mem_sdiff.mp (mem_inter.mp hγ).1).2
          have hγnF' : γ ∉ Forb w' := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hγ).2).1).2
          have hγnW' : γ ∉ used w' := (mem_sdiff.mp (mem_inter.mp hγ).2).2
          have hγ_ne_cw : γ ≠ cw := fun h => hγnA (h ▸ hcw_usedA)
          have hpair_ne_ab : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ({qa, w₁} : Block13) ≠ {qb, w₂} := fun w₁ hw1 w₂ hw2 h => by
            have : qa ∈ ({qb, w₂} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : qa = qb ∨ qa = w₂) with h1 | h2
            · exact hqab h1
            · exact hqaW (h2 ▸ hw2)
          have hpair_inj_a : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ({qa, w₁} : Block13) = {qa, w₂} → w₁ = w₂ := fun w₁ hw1 w₂ hw2 h => by
            have : w₁ ∈ ({qa, w₂} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : w₁ = qa ∨ w₁ = w₂) with h1 | h2
            · exact absurd (h1 ▸ hw1) hqaW
            · exact h2
          have hVa1 : ∀ w ∈ W, ({qa, w} : Block13) ∈ P → col1 {qa, w} ∈ Ava \ Forb w := fun w hwW heP => by
            dsimp only [col1]; split_ifs with h
            · have hweq := hpair_inj_a w hwW w' hw'W h; subst hweq; exact mem_sdiff.mpr ⟨hγA, hγnF'⟩
            · exact hVa w hwW heP
          have hVb1 : ∀ w ∈ W, ({qb, w} : Block13) ∈ P → col1 {qb, w} ∈ Avb \ Forb w := fun w hwW heP => by
            dsimp only [col1]; rw [if_neg (hpair_ne_ab w' hw'W w hwW).symm]; exact hVb w hwW heP
          have hVp1 : ∀ x₁ ∈ P, ∀ x₂ ∈ P, x₁ ≠ x₂ → (x₁ ∩ x₂).Nonempty → col1 x₁ ≠ col1 x₂ := fun x₁ h1 x₂ h2 hne hint => by
            dsimp only [col1]
            have hchk : ∀ e ∈ P, e ≠ {qa, w'} → (({qa, w'} : Block13) ∩ e).Nonempty → col e ≠ γ := fun e heP _ hint' hγe => by
              obtain ⟨x, hx⟩ := hint'
              rcases (by simpa using (mem_inter.mp hx).1 : x = qa ∨ x = w') with rfl | rfl
              · exact hγnA (hγe ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
              · exact hγnW' (hγe ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hx).2⟩))
            by_cases hx1 : x₁ = {qa, w'}
            · have hx2 : x₂ ≠ {qa, w'} := hx1 ▸ hne.symm
              rw [if_pos hx1, if_neg hx2]; exact (hchk x₂ h2 hx2 (hx1 ▸ hint)).symm
            · by_cases hx2 : x₂ = {qa, w'}
              · rw [if_neg hx1, if_pos hx2]; exact hchk x₁ h1 hx1 (by rw [inter_comm]; exact hx2 ▸ hint)
              · rw [if_neg hx1, if_neg hx2]; exact hVp x₁ h1 x₂ h2 hne hint
          have hcw_free1 : ∀ c, ({qb, w0} : Block13) ∈ P → Ava \ Forb w0 = {c} → col1 {qb, w0} = c →
              c ∉ (P.filter fun e => qa ∈ e).image col1 := fun c _ hLeq hcolb hmem => by
            have hceq : c = cw := by
              have : c ∈ ({cw} : Finset (Fin 7)) := hL_eq ▸ hLeq ▸ mem_singleton_self c
              exact mem_singleton.mp this
            subst hceq
            obtain ⟨e, hef, hce⟩ := mem_image.mp hmem
            obtain ⟨heP, hqa_e⟩ := mem_filter.mp hef
            dsimp only [col1] at hce
            by_cases he1 : e = {qa, w'}
            · rw [if_pos he1] at hce; exact hγ_ne_cw hce
            · rw [if_neg he1] at hce
              exact hVp e heP {qa, w'} he1P he1 ⟨qa, mem_inter.mpr ⟨hqa_e, mem_insert_self _ _⟩⟩ (hce.trans hcol_e1.symm)
          obtain ⟨col', h1', h2', h3'⟩ := hcore col1 hVa1 hVb1 hVp1 hcw_free1
          exact ⟨insert {qa, w0} P, col', insert_subset he0H hPsub, h1', h2', h3', by rw [card_insert_of_notMem he0nP]; omega⟩
        · exfalso
          have : qa ∈ ({qb, w'} : Block13) := h2 ▸ hqa_e1
          rcases (by simpa using this : qa = qb ∨ qa = w') with h | h
          · exact hqab h
          · exact hqaW (h ▸ hw'W)
      · push Not at hbad
        obtain ⟨col', h1', h2', h3'⟩ := hcore col hVa hVb hVp hbad
        exact ⟨insert {qa, w0} P, col', insert_subset he0H hPsub, h1', h2', h3', by rw [card_insert_of_notMem he0nP]; omega⟩
    intro P col ⟨hPsub, hV1, hV2, hVp⟩ hPne
    have hPss : (H \ P).Nonempty := sdiff_nonempty.mpr fun hsub => hPne (Subset.antisymm hPsub hsub)
    obtain ⟨e, he⟩ := hPss
    have heH : e ∈ H := (mem_sdiff.mp he).1; have henP : e ∉ P := (mem_sdiff.mp he).2
    obtain ⟨w0, hw0W, rfl | rfl⟩ := hH e heH
    · obtain ⟨P', col', h1, h2, h3, h4, hlt⟩ := hsym q₁ q₂ hq12 hq1W hq2W Av1 Av2 hH hAv1 hAv2 hL1_1 hL2
        P col hPsub hV1 hV2 hVp w0 hw0W heH henP
      exact ⟨P', col', ⟨h1, h2, h3, h4⟩, hlt⟩
    · have hH' : ∀ x ∈ H, ∃ w ∈ W, x = {q₂, w} ∨ x = {q₁, w} := fun x hx => by
        obtain ⟨w, hw, h | h⟩ := hH x hx
        · exact ⟨w, hw, Or.inr h⟩
        · exact ⟨w, hw, Or.inl h⟩
      have hL2' : ∀ w ∈ W, ({q₂, w} : Block13) ∈ H → ({q₁, w} : Block13) ∈ H →
          2 ≤ ((Av2 \ Forb w) ∪ (Av1 \ Forb w)).card := fun w hw h2 h1 => by
        rw [union_comm]; exact hL2 w hw h1 h2
      obtain ⟨P', col', h1, h2, h3, h4, hlt⟩ := hsym q₂ q₁ hq12.symm hq2W hq1W Av2 Av1 hH' hAv2 hAv1 hL1_2 hL2'
        P col hPsub hV2 hV1 hVp w0 hw0W heH henP
      exact ⟨P', col', ⟨h1, h3, h2, h4⟩, hlt⟩
  -- Strong induction on H.card - P.card from P = ∅ up to P = H!
  suffices h : ∀ k : ℕ, ∀ P : Finset Block13, ∀ col : Block13 → Fin 7,
      Valid P col → H.card - P.card = k →
      ∃ col' : Block13 → Fin 7, Valid H col' by
    obtain ⟨col', _, h1, h2, h3⟩ := h H.card ∅ (fun _ => 0)
      ⟨empty_subset _, fun _ _ h => absurd h (notMem_empty _), fun _ _ h => absurd h (notMem_empty _),
        fun _ h => absurd h (notMem_empty _)⟩ (by simp)
    exact ⟨col', h1, h2, h3⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P col hV hk
    by_cases hPeq : P = H
    · exact ⟨col, hPeq ▸ hV⟩
    · obtain ⟨P', col', hV', hlt⟩ := hstep P col hV hPeq
      have hle : P'.card ≤ H.card := card_le_card hV'.1
      have hlt' : H.card - P'.card < k := by omega
      exact ih (H.card - P'.card) hlt' P' col' hV' rfl

/-- Available `Fin 7` colors for an edge `e` under forbidden sets `Forb7`. -/
def k42List7 (Forb7 : Fin 13 → Finset (Fin 7)) (e : Block13) : Finset (Fin 7) :=
  Finset.univ.filter fun c => ∀ x ∈ e, c ∉ Forb7 x

/-- Matching score for `k_4 = 2` Case 2: prioritizes `|M ∩ B7|`, `|M|`, `|M ∩ B1|`, `|V(M) ∩ {q₁, q₂}|`. -/
def k42Score (EQQ : Finset Block13) (Forb7 : Fin 13 → Finset (Fin 7)) (q₁ q₂ : Fin 13)
    (X : Finset Block13) : ℕ :=
  1000 * (X ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card +
  100 * X.card +
  10 * (X ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card +
  ((X.biUnion id) ∩ {q₁, q₂}).card

lemma k42List7_pair (Forb7 : Fin 13 → Finset (Fin 7)) (u v : Fin 13) :
    k42List7 Forb7 {u, v} = (Finset.univ \ Forb7 u) \ Forb7 v := by
  ext c; simp only [k42List7, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩, fun ⟨h1, h2⟩ x hx => by rcases hx with rfl | rfl <;> assumption⟩

lemma k42_at_most_one_B01 (W : Block13) (Forb7 : Fin 13 → Finset (Fin 7))
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (q : Fin 13) (hFq : (Forb7 q).card ≤ 3)
    (w₁ : Fin 13) (hw1 : w₁ ∈ W) (w₂ : Fin 13) (hw2 : w₂ ∈ W) (hw12 : w₁ ≠ w₂)
    (hL1 : (k42List7 Forb7 {q, w₁}).card ≤ 1) (hL2 : (k42List7 Forb7 {q, w₂}).card ≤ 1) : False := by
  let Avq := Finset.univ \ Forb7 q
  have hAvq : 4 ≤ Avq.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have h1 : Avq.card - 1 ≤ (Avq ∩ Forb7 w₁).card := by
    have hs := card_sdiff_add_card_inter Avq (Forb7 w₁)
    rw [← k42List7_pair] at hs; omega
  have h2 : Avq.card - 1 ≤ (Avq ∩ Forb7 w₂).card := by
    have hs := card_sdiff_add_card_inter Avq (Forb7 w₂)
    rw [← k42List7_pair] at hs; omega
  have hu := card_union_add_card_inter (Avq ∩ Forb7 w₁) (Avq ∩ Forb7 w₂)
  have hule : ((Avq ∩ Forb7 w₁) ∪ (Avq ∩ Forb7 w₂)).card ≤ Avq.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have hint : ((Avq ∩ Forb7 w₁) ∩ (Avq ∩ Forb7 w₂)).card ≤ (Forb7 w₁ ∩ Forb7 w₂).card :=
    card_le_card fun c hc => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hc).1).2, (mem_inter.mp (mem_inter.mp hc).2).2⟩
  have hle1 := hinterW w₁ hw1 w₂ hw2 hw12
  omega

lemma k42_M_card_le3 (Q : Block13) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    2 * M.card = (M.biUnion id).card ∧ M.card ≤ 3 := by
  have h2M : 2 * M.card = (M.biUnion id).card := by
    have hpw : (M : Set Block13).PairwiseDisjoint id := fun a ha b hb hne => hMmatch a ha b hb hne
    rw [card_biUnion hpw]
    calc 2 * M.card = ∑ _m ∈ M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ m ∈ M, m.card := sum_congr rfl fun m hm => (hEQQ2 m (hMsub hm)).symm
  have hle6 : (M.biUnion id).card ≤ 6 :=
    (card_le_card (biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm))).trans (by omega)
  exact ⟨h2M, by omega⟩

lemma k42_M_max_card (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (M' : Finset Block13) (hM'sub : M' ⊆ EQQ) (hM'm : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7 : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card ≤
      (M' ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card) :
    M'.card ≤ M.card := by
  have hsc := hM_max M' hM'sub hM'm
  have hM3 := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).2
  have hB1M : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card ≤ 3 :=
    (card_le_card inter_subset_left).trans hM3
  have hqM : ((M.biUnion id) ∩ {q₁, q₂}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
  unfold k42Score at hsc; omega

lemma k42_notVM_adj_VM (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (e : Block13) (heEQQ : e ∈ EQQ) (u : Fin 13) (hue : u ∈ e) (hunVM : u ∉ M.biUnion id) :
    ∃ x ∈ e, x ≠ u ∧ x ∈ M.biUnion id := by
  obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (hEQQ2 e heEQQ)
  have hex : ∃ x ∈ e, x ≠ u ∧ e = {u, x} := by
    rcases (by simpa [heab] using hue : u = a ∨ u = b) with rfl | rfl
    · exact ⟨b, heab ▸ mem_insert_of_mem (mem_singleton_self _), hab.symm, heab⟩
    · exact ⟨a, heab ▸ mem_insert_self _ _, hab, heab.trans (pair_comm _ _)⟩
  obtain ⟨x, hxe, hxu, heux⟩ := hex
  refine ⟨x, hxe, hxu, ?_⟩
  by_contra hxnVM
  have hdj : ∀ m ∈ M, Disjoint e m := fun m hmM => disjoint_left.mpr fun y hye hym => by
    rw [heux] at hye
    rcases (by simpa using hye : y = u ∨ y = x) with rfl | rfl
    · exact hunVM (mem_biUnion.mpr ⟨m, hmM, hym⟩)
    · exact hxnVM (mem_biUnion.mpr ⟨m, hmM, hym⟩)
  have henM : e ∉ M := fun heM => hunVM (mem_biUnion.mpr ⟨e, heM, hue⟩)
  have hle := k42_M_max_card Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
    (insert e M) (insert_subset heEQQ hMsub)
    (fun e₁ h1 e₂ h2 hne => by
      rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
      · exact absurd rfl hne
      · exact hdj e₂ h2M
      · exact (hdj e₁ h1M).symm
      · exact hMmatch e₁ h1M e₂ h2M hne)
    (card_le_card fun z hz => mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩)
  rw [card_insert_of_notMem henM] at hle; omega

lemma k42_swap_M (q₁ q₂ : Fin 13)
    (EQQ M : Finset Block13) (Forb7 : Fin 13 → Finset (Fin 7))
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (m : Block13) (hmM : m ∈ M) (e : Block13) (heEQQ : e ∈ EQQ) (henM : e ∉ M)
    (hdj : ∀ m' ∈ M.erase m, Disjoint e m') :
    let B7 := EQQ.filter fun x => (k42List7 Forb7 x).card = 0
    let B1 := EQQ.filter fun x => (k42List7 Forb7 x).card = 1
    1000 * ((if e ∈ B7 then 1 else 0) : ℕ) + 10 * (if e ∈ B1 then 1 else 0) + (((insert e (M.erase m)).biUnion id) ∩ {q₁, q₂}).card ≤
    1000 * ((if m ∈ B7 then 1 else 0) : ℕ) + 10 * (if m ∈ B1 then 1 else 0) + ((M.biUnion id) ∩ {q₁, q₂}).card := by
  intro B7 B1
  let M' := insert e (M.erase m)
  have hM'sub : M' ⊆ EQQ := insert_subset heEQQ ((erase_subset _ _).trans hMsub)
  have hM'm : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdj e₂ h2'
    · exact (hdj e₁ h1').symm
    · exact hMmatch e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
  have hsc := hM_max M' hM'sub hM'm
  have henM' : e ∉ M.erase m := fun h => henM (mem_of_mem_erase h)
  have hM'card : M'.card = M.card := by
    rw [card_insert_of_notMem henM', card_erase_of_mem hmM]
    have hpos : 1 ≤ M.card := card_pos.mpr ⟨m, hmM⟩; omega
  have hupd : ∀ S : Finset Block13, (M' ∩ S).card + (if m ∈ S then 1 else 0) = (M ∩ S).card + (if e ∈ S then 1 else 0) := fun S => by
    have h1 : M' ∩ S = (if e ∈ S then insert e ((M.erase m) ∩ S) else (M.erase m) ∩ S) := by
      ext x; simp only [M', mem_inter, mem_insert, mem_erase]
      split_ifs with heS
      · simp only [mem_insert, mem_inter, mem_erase]
        exact ⟨by rintro ⟨rfl | h, hx⟩; exact Or.inl rfl; exact Or.inr ⟨h, hx⟩,
          by rintro (rfl | ⟨h, hx⟩); exact ⟨Or.inl rfl, heS⟩; exact ⟨Or.inr h, hx⟩⟩
      · simp only [mem_inter, mem_erase]
        exact ⟨by rintro ⟨rfl | h, hx⟩; exact absurd hx heS; exact ⟨h, hx⟩,
          by rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩⟩
    have h2 : (M.erase m) ∩ S = (M ∩ S).erase m := by ext x; simp only [mem_inter, mem_erase]; tauto
    rw [h1, h2]
    have hne_er : e ∉ (M ∩ S).erase m := fun h => henM (mem_inter.mp (mem_of_mem_erase h)).1
    by_cases heS : e ∈ S <;> by_cases hmS : m ∈ S
    · simp only [if_pos heS, if_pos hmS, card_insert_of_notMem hne_er, card_erase_of_mem (mem_inter.mpr ⟨hmM, hmS⟩)]
      have hpos : 1 ≤ (M ∩ S).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hmM, hmS⟩⟩; omega
    · simp only [if_pos heS, if_neg hmS, erase_eq_of_notMem (fun h => hmS (mem_inter.mp h).2), card_insert_of_notMem (fun h => henM (mem_inter.mp h).1)]
    · simp only [if_neg heS, if_pos hmS, card_erase_of_mem (mem_inter.mpr ⟨hmM, hmS⟩)]
      have hpos : 1 ≤ (M ∩ S).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hmM, hmS⟩⟩; omega
    · simp only [if_neg heS, if_neg hmS, erase_eq_of_notMem (fun h => hmS (mem_inter.mp h).2)]
  have hB7_eq := hupd B7
  have hB1_eq := hupd B1
  unfold k42Score at hsc
  change 1000 * (M' ∩ B7).card + 100 * M'.card + 10 * (M' ∩ B1).card + ((M'.biUnion id) ∩ {q₁, q₂}).card ≤
    1000 * (M ∩ B7).card + 100 * M.card + 10 * (M ∩ B1).card + ((M.biUnion id) ∩ {q₁, q₂}).card at hsc
  dsimp only [M'] at hsc hM'card hB7_eq hB1_eq ⊢
  omega


set_option maxHeartbeats 2400000 in
/-- If `qa ∈ {q₁, q₂} \ VM` has `{qa, x} ∈ EQQ` with `{x, y} ∈ M` and `{x, y} ⊆ W`, then `{x, y} ∉ B1`. -/
lemma k42_no_qout_WB1
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hQ6 : Q.card = 6)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (_hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card)
    (hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card)
    (hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card)
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (qa : Fin 13) (hqa_q : qa ∈ ({q₁, q₂} : Block13)) (hqanVM : qa ∉ M.biUnion id)
    (x y : Fin 13) (_hxy : x ≠ y) (hqax : ({qa, x} : Block13) ∈ EQQ)
    (hmxyM : ({x, y} : Block13) ∈ M) (hmxyW : ({x, y} : Block13) ⊆ W) :
    (k42List7 Forb7 {x, y}).card ≠ 1 := by
  intro hL1
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hxW : x ∈ W := hmxyW (mem_insert_self _ _)
  have hyW : y ∈ W := hmxyW (mem_insert_of_mem (mem_singleton_self _))
  have hqaQ : qa ∈ Q := by rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl <;> assumption
  have hqaW : qa ∉ W := by rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl <;> assumption
  have hqa_ne_x : qa ≠ x := fun h => hqaW (h ▸ hxW)
  have hqa_ne_y : qa ≠ y := fun h => hqaW (h ▸ hyW)
  have hqax_ne_xy : ({qa, x} : Block13) ≠ {x, y} := fun h => hqaW (hmxyW (h ▸ mem_insert_self _ _))
  have hdx_ge2 : 2 ≤ (EQQ.filter fun e => x ∈ e).card := by
    have hsub : ({({qa, x} : Block13), {x, y}} : Finset Block13) ⊆ EQQ.filter fun e => x ∈ e :=
      insert_subset (mem_filter.mpr ⟨hqax, mem_insert_of_mem (mem_singleton_self _)⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hMsub hmxyM, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hqax_ne_xy] at this
  have hdy_ge1 : 1 ≤ (EQQ.filter fun e => y ∈ e).card :=
    card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨hMsub hmxyM, mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have hdj_Ext : Disjoint (Ext.filter fun D => x ∈ D) (Ext.filter fun D => y ∈ D) :=
    disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ {x, y} (hMsub hmxyM) D (mem_filter.mp h1).1
      (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
  have hsum6 : 6 ≤ (Ext.filter fun D => x ∈ D).card + (Ext.filter fun D => y ∈ D).card := by
    rw [← hForbW_card x hxW, ← hForbW_card y hyW]
    have h1 : (Finset.univ \ (Forb7 x ∪ Forb7 y)).card = 1 := by
      rw [← hL1, k42List7_pair]; congr 1; ext c; simp only [mem_sdiff, mem_union]; tauto
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_union_add_card_inter (Forb7 x) (Forb7 y); omega
  have hun_Ext : (Ext.filter fun D => x ∈ D) ∪ (Ext.filter fun D => y ∈ D) = Ext :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hdj_Ext]; omega)
  have hExt_qa_sub : Ext.filter (fun D => qa ∈ D) ⊆ Ext.filter fun D => y ∈ D := fun D hD => by
    rcases mem_union.mp (hun_Ext.symm ▸ (mem_filter.mp hD).1) with h1 | h2
    · exfalso; exact hExt_disj_EQQ {qa, x} hqax D (mem_filter.mp hD).1
        (insert_subset (mem_filter.mp hD).2 (singleton_subset_iff.mpr (mem_filter.mp h1).2))
    · exact h2
  -- Pick wd ∈ (Q \ VM).erase qa and get D0 = {qa, y, wd} ⊆ Q FIRST!
  have hM_lt3 : M.card < 3 := by
    by_contra hge
    have hVMeq : VM = Q := eq_of_subset_of_card_le hVM_sub_Q (by omega)
    exact hqanVM (by change qa ∈ VM; rw [hVMeq]; exact hqaQ)
  have hQVM_ge2 : 2 ≤ (Q \ VM).card := by rw [card_sdiff_of_subset hVM_sub_Q, hQ6]; omega
  have hqa_in_QVM : qa ∈ Q \ VM := mem_sdiff.mpr ⟨hqaQ, hqanVM⟩
  obtain ⟨wd, hwd_er⟩ := card_pos.mp (by rw [card_erase_of_mem hqa_in_QVM]; omega : 0 < ((Q \ VM).erase qa).card)
  have hwd_ne_qa : wd ≠ qa := (mem_erase.mp hwd_er).1
  have hwdQ : wd ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hwd_er)).1
  have hwdnVM : wd ∉ VM := (mem_sdiff.mp (mem_of_mem_erase hwd_er)).2
  have hqawd_notE : ({qa, wd} : Block13) ∉ EQQ := fun hE => by
    obtain ⟨z, hz, hzne, hzVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {qa, wd} hE qa (mem_insert_self _ _) hqanVM
    rcases (by simpa using hz : z = qa ∨ z = wd) with rfl | rfl
    · exact hzne rfl
    · exact hwdnVM hzVM
  obtain ⟨D0, hD0E, hqaD0, hwdD0⟩ := (hcovQ qa hqaQ wd hwdQ hwd_ne_qa.symm).resolve_left hqawd_notE
  have hyD0 : y ∈ D0 := (mem_filter.mp (hExt_qa_sub (mem_filter.mpr ⟨hD0E, hqaD0⟩))).2
  have hwd_ne_y : wd ≠ y := fun h => hwdnVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_of_mem (mem_singleton_self _)⟩)
  have hwd_ne_x : wd ≠ x := fun h => hwdnVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_self _ _⟩)
  have hD0_eq : D0 = {qa, y, wd} := (eq_of_subset_of_card_le
    (insert_subset hqaD0 (insert_subset hyD0 (singleton_subset_iff.mpr hwdD0)))
    (by rw [card_insert_of_notMem (by simp [hqa_ne_y, hwd_ne_qa.symm]), card_pair hwd_ne_y.symm, hExt3 D0 hD0E])).symm
  have hD0_subQ : D0 ⊆ Q := by
    rw [hD0_eq]; exact insert_subset hqaQ (insert_subset (hEQQsub _ (hMsub hmxyM) (mem_insert_of_mem (mem_singleton_self _)))
      (singleton_subset_iff.mpr hwdQ))
  have hy_ge1Q : 1 ≤ (Ext.filter fun D => y ∈ D ∧ D ⊆ Q).card :=
    card_pos.mpr ⟨D0, mem_filter.mpr ⟨hD0E, hyD0, hD0_subQ⟩⟩
  have hx_t := hdW_tight x hxW; have hy_t := hdW_tight y hyW
  have hx_noQ : (Ext.filter fun D => x ∈ D ∧ D ⊆ Q).card = 0 := by omega
  have hy_eq1Q : (Ext.filter fun D => y ∈ D ∧ D ⊆ Q).card = 1 := by omega
  have hD_other_le2 : ∀ D ∈ Ext, D ≠ D0 → (D ∩ Q).card ≤ 2 := fun D hDE hne => by
    have hnotQ : ¬ D ⊆ Q := fun hsubQ => by
      rcases mem_union.mp (hun_Ext.symm ▸ hDE) with h1 | h2
      · have hpos : 0 < (Ext.filter fun D' => x ∈ D' ∧ D' ⊆ Q).card :=
          card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, (mem_filter.mp h1).2, hsubQ⟩⟩
        omega
      · have hsub : ({D, D0} : Finset Block13) ⊆ Ext.filter fun D' => y ∈ D' ∧ D' ⊆ Q :=
          insert_subset (mem_filter.mpr ⟨hDE, (mem_filter.mp h2).2, hsubQ⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hD0E, hyD0, hD0_subQ⟩))
        have := card_le_card hsub; rw [card_pair hne] at this; omega
    have hss : D ∩ Q ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => hnotQ (heq ▸ inter_subset_right)⟩
    have hlt := card_lt_card hss; have := hExt3 D hDE; omega
  have hpair_in_EQQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      ¬ ({u, v} : Block13) ⊆ D0 → ({u, v} : Block13) ∈ EQQ := fun u huQ v hvQ huv hux huy hvx hvy hnotD0 => by
    rcases hcovQ u huQ v hvQ huv with h | ⟨D, hDE, huD, hvD⟩
    · exact h
    · exfalso
      by_cases hD0 : D = D0
      · exact hnotD0 (hD0 ▸ insert_subset huD (singleton_subset_iff.mpr hvD))
      · have hle2 := hD_other_le2 D hDE hD0
        rcases mem_union.mp (hun_Ext.symm ▸ hDE) with h1 | h2
        · have hsub : ({u, v, x} : Block13) ⊆ D ∩ Q :=
            insert_subset (mem_inter.mpr ⟨huD, huQ⟩)
              (insert_subset (mem_inter.mpr ⟨hvD, hvQ⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, hEQQsub _ (hMsub hmxyM) (mem_insert_self _ _)⟩)))
          have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [huv, hux]), card_pair hvx] at h3; omega
        · have hsub : ({u, v, y} : Block13) ⊆ D ∩ Q :=
            insert_subset (mem_inter.mpr ⟨huD, huQ⟩)
              (insert_subset (mem_inter.mpr ⟨hvD, hvQ⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hEQQsub _ (hMsub hmxyM) (mem_insert_of_mem (mem_singleton_self _))⟩)))
          have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [huv, huy]), card_pair hvy] at h3; omega
  by_cases hM1 : M.card = 1
  · have hcard4 : (Q \ VM).card = 4 := by rw [card_sdiff_of_subset hVM_sub_Q, hQ6]; omega
    obtain ⟨z, hz⟩ := card_pos.mp (by
      rw [card_erase_of_mem hwd_er, card_erase_of_mem hqa_in_QVM, hcard4]; omega : 0 < (((Q \ VM).erase qa).erase wd).card)
    have hz_ne_wd : z ≠ wd := (mem_erase.mp hz).1
    have hz_ne_qa : z ≠ qa := (mem_erase.mp (mem_of_mem_erase hz)).1
    have hzQ : z ∈ Q := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hz))).1
    have hznVM : z ∉ VM := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2
    have hzx : z ≠ x := fun h => hznVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_self _ _⟩)
    have hzy : z ≠ y := fun h => hznVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hnotD0 : ¬ ({qa, z} : Block13) ⊆ D0 := fun hsub => by
      have hzD0 : z ∈ D0 := hsub (mem_insert_of_mem (mem_singleton_self _))
      rw [hD0_eq] at hzD0
      rcases (by simpa using hzD0 : z = qa ∨ z = y ∨ z = wd) with h | h | h
      · exact hz_ne_qa h
      · exact hzy h
      · exact hz_ne_wd h
    have hqaz := hpair_in_EQQ qa hqaQ z hzQ hz_ne_qa.symm hqa_ne_x hqa_ne_y hzx hzy hnotD0
    obtain ⟨w', hw', hw'ne, hw'VM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {qa, z} hqaz qa (mem_insert_self _ _) hqanVM
    rcases (by simpa using hw' : w' = qa ∨ w' = z) with rfl | rfl
    · exact hw'ne rfl
    · exact hznVM hw'VM
  · have hM2 : M.card = 2 := by have hpos : 1 ≤ M.card := card_pos.mpr ⟨{x, y}, hmxyM⟩; omega
    obtain ⟨m2, hm2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hmxyM, hM2]; omega : 0 < (M.erase {x, y}).card)
    have hm2_ne : m2 ≠ {x, y} := (mem_erase.mp hm2_er).1
    have hm2M : m2 ∈ M := mem_of_mem_erase hm2_er
    obtain ⟨a, b, hab, hm2ab⟩ := card_eq_two.mp (hEQQ2 m2 (hMsub hm2M))
    have hdj_m2 : Disjoint m2 {x, y} := hMmatch m2 hm2M {x, y} hmxyM hm2_ne
    have haQ : a ∈ Q := hEQQsub m2 (hMsub hm2M) (hm2ab ▸ mem_insert_self _ _)
    have hbQ : b ∈ Q := hEQQsub m2 (hMsub hm2M) (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _))
    have haVM : a ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2ab ▸ mem_insert_self _ _⟩
    have hbVM : b ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hax : a ≠ x := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hay : a ≠ y := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hbx : b ≠ x := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hby : b ≠ y := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hqa_ne_a : qa ≠ a := fun h => hqanVM (h ▸ haVM)
    have hwd_ne_b : wd ≠ b := fun h => hwdnVM (h ▸ hbVM)
    have hnotD0_a : ¬ ({qa, a} : Block13) ⊆ D0 := fun hsub => by
      have haD0 : a ∈ D0 := hsub (mem_insert_of_mem (mem_singleton_self _))
      rw [hD0_eq] at haD0
      rcases (by simpa using haD0 : a = qa ∨ a = y ∨ a = wd) with h | h | h
      · exact hqa_ne_a h.symm
      · exact hay h
      · exact hwdnVM (h ▸ haVM)
    have hnotD0_b : ¬ ({wd, b} : Block13) ⊆ D0 := fun hsub => by
      have hbD0 : b ∈ D0 := hsub (mem_insert_of_mem (mem_singleton_self _))
      rw [hD0_eq] at hbD0
      rcases (by simpa using hbD0 : b = qa ∨ b = y ∨ b = wd) with h | h | h
      · exact hqanVM (h ▸ hbVM)
      · exact hby h
      · exact hwd_ne_b h.symm
    have hqaa := hpair_in_EQQ qa hqaQ a haQ hqa_ne_a hqa_ne_x hqa_ne_y hax hay hnotD0_a
    have hwdb := hpair_in_EQQ wd hwdQ b hbQ hwd_ne_b hwd_ne_x hwd_ne_y hbx hby hnotD0_b
    have hm2_notB7 : m2 ∉ B7 := fun hm2B7 => by
      have hdj_m2_D0 : Disjoint m2 D0 := disjoint_left.mpr fun z hzm hzD0 => by
        rw [hm2ab] at hzm; rw [hD0_eq] at hzD0
        rcases (by simpa using hzm : z = a ∨ z = b) with rfl | rfl <;>
          rcases (by simpa using hzD0 : _ = qa ∨ _ = y ∨ _ = wd) with h | h | h
        · exact hqa_ne_a h.symm
        · exact hay h
        · exact hwdnVM (h ▸ haVM)
        · exact hqanVM (h ▸ hbVM)
        · exact hby h
        · exact hwd_ne_b h.symm
      have ha_nD0 : a ∉ D0 := fun h => disjoint_left.mp hdj_m2_D0 (hm2ab ▸ mem_insert_self _ _) h
      have hb_nD0 : b ∉ D0 := fun h => disjoint_left.mp hdj_m2_D0 (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)) h
      have hdj_ab : Disjoint (Ext.filter fun D => a ∈ D) (Ext.filter fun D => b ∈ D) :=
        disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ m2 (hMsub hm2M) D (mem_filter.mp h1).1
          (by rw [hm2ab]; exact insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
      have hsub_er : (Ext.filter fun D => a ∈ D) ∪ (Ext.filter fun D => b ∈ D) ⊆ Ext.erase D0 := fun D hD => by
        rcases mem_union.mp hD with h1 | h2
        · exact mem_erase.mpr ⟨fun h => ha_nD0 (h ▸ (mem_filter.mp h1).2), (mem_filter.mp h1).1⟩
        · exact mem_erase.mpr ⟨fun h => hb_nD0 (h ▸ (mem_filter.mp h2).2), (mem_filter.mp h2).1⟩
      have hsum_le5 : (Ext.filter fun D => a ∈ D).card + (Ext.filter fun D => b ∈ D).card ≤ 5 := by
        rw [← card_union_of_disjoint hdj_ab]
        exact (card_le_card hsub_er).trans (by rw [card_erase_of_mem hD0E]; omega)
      have hFa : (Forb7 a).card ≤ (Ext.filter fun D => a ∈ D).card + (if a = q₁ ∨ a = q₂ then 1 else 0) := by
        by_cases ha1 : a = q₁
        · subst ha1; rw [if_pos (Or.inl rfl), hForbq1_card]; omega
        · by_cases ha2 : a = q₂
          · subst ha2; rw [if_pos (Or.inr rfl), hForbq2_card]; omega
          · rw [if_neg (by tauto), add_zero]
            have haW : a ∈ W := by rw [hQ_eq] at haQ; simpa [ha1, ha2] using haQ
            rw [hForbW_card a haW]
      have hFb : (Forb7 b).card ≤ (Ext.filter fun D => b ∈ D).card + (if b = q₁ ∨ b = q₂ then 1 else 0) := by
        by_cases hb1 : b = q₁
        · subst hb1; rw [if_pos (Or.inl rfl), hForbq1_card]; omega
        · by_cases hb2 : b = q₂
          · subst hb2; rw [if_pos (Or.inr rfl), hForbq2_card]; omega
          · rw [if_neg (by tauto), add_zero]
            have hbW : b ∈ W := by rw [hQ_eq] at hbQ; simpa [hb1, hb2] using hbQ
            rw [hForbW_card b hbW]
      have hnot_both_q : ¬ ((a = q₁ ∨ a = q₂) ∧ (b = q₁ ∨ b = q₂)) := fun ⟨h1, h2⟩ => by
        rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl
        · rcases h1 with rfl | rfl
          · exact hqa_ne_a rfl
          · rcases h2 with rfl | rfl; exact hqanVM hbVM; exact hab rfl
        · rcases h1 with rfl | rfl
          · rcases h2 with rfl | rfl; exact hab rfl; exact hqanVM hbVM
          · exact hqa_ne_a rfl
      have hFsum_le6 : (Forb7 a).card + (Forb7 b).card ≤ 6 := by
        split_ifs at hFa hFb with h1 h2 h2
        · exact absurd ⟨h1, h2⟩ hnot_both_q
        all_goals omega
      have h0 : ((Finset.univ \ Forb7 a) \ Forb7 b).card = 0 := by
        rw [← k42List7_pair, ← hm2ab]; exact (mem_filter.mp hm2B7).2
      have h1 : (Finset.univ \ (Forb7 a ∪ Forb7 b)).card = 0 := by
        convert h0 using 2; ext c; simp only [mem_sdiff, mem_union]; tauto
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
      have h2 := card_union_add_card_inter (Forb7 a) (Forb7 b); omega
    have hmxy_notB7 : ({x, y} : Block13) ∉ B7 := fun h7 => by
      obtain ⟨z, hz⟩ := hB7_hits_q {x, y} (hMsub hmxyM) (mem_filter.mp h7).2
      have hzW : z ∈ W := hmxyW (mem_inter.mp hz).1
      rcases (by simpa using (mem_inter.mp hz).2 : z = q₁ ∨ z = q₂) with rfl | rfl <;> contradiction
    have hM_eq2 : M = {{x, y}, m2} := (eq_of_subset_of_card_le
      (insert_subset hmxyM (singleton_subset_iff.mpr hm2M)) (by rw [card_pair hm2_ne.symm, hM2])).symm
    have hMB7_0 : (M ∩ B7).card = 0 := by
      rw [card_eq_zero]; ext e; simp only [hM_eq2, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, he7⟩; exact hmxy_notB7 he7; exact hm2_notB7 he7
    let M' : Finset Block13 := {{qa, a}, {wd, b}, {x, y}}
    have hd12 : Disjoint ({qa, a} : Block13) {wd, b} := disjoint_left.mpr fun z h1 h2 => by
      rcases (by simpa using h1 : z = qa ∨ z = a) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = wd ∨ _ = b) with h | h
      · exact hwd_ne_qa h.symm
      · exact hqanVM (h ▸ hbVM)
      · exact hwdnVM (h ▸ haVM)
      · exact hab h
    have hd13 : Disjoint ({qa, a} : Block13) {x, y} := disjoint_left.mpr fun z h1 h2 => by
      rcases (by simpa using h1 : z = qa ∨ z = a) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = x ∨ _ = y) with h | h
      · exact hqa_ne_x h
      · exact hqa_ne_y h
      · exact hax h
      · exact hay h
    have hd23 : Disjoint ({wd, b} : Block13) {x, y} := disjoint_left.mpr fun z h1 h2 => by
      rcases (by simpa using h1 : z = wd ∨ z = b) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = x ∨ _ = y) with h | h
      · exact hwd_ne_x h
      · exact hwd_ne_y h
      · exact hbx h
      · exact hby h
    have hne12 : ({qa, a} : Block13) ≠ {wd, b} := fun h => disjoint_left.mp hd12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hne13 : ({qa, a} : Block13) ≠ {x, y} := fun h => disjoint_left.mp hd13 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hne23 : ({wd, b} : Block13) ≠ {x, y} := fun h => disjoint_left.mp hd23 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hle := k42_M_max_card Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max M'
      (insert_subset hqaa (insert_subset hwdb (singleton_subset_iff.mpr (hMsub hmxyM))))
      (fun e₁ h1 e₂ h2 hne => by
        rcases (by simpa [M'] using h1 : e₁ = {qa, a} ∨ e₁ = {wd, b} ∨ e₁ = {x, y}) with rfl | rfl | rfl <;>
          rcases (by simpa [M'] using h2 : e₂ = {qa, a} ∨ e₂ = {wd, b} ∨ e₂ = {x, y}) with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hd12
        · exact hd13
        · exact hd12.symm
        · exact absurd rfl hne
        · exact hd23
        · exact hd13.symm
        · exact hd23.symm
        · exact absurd rfl hne)
      (by dsimp only [B7] at hMB7_0; omega)
    have hM'3 : M'.card = 3 := by
      dsimp only [M']; rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
    omega

set_option maxHeartbeats 2400000 in
/-- Half 1 subcase when `qa ∉ VM` and `qb ∈ VM` (`{qa, qb} = {q₁, q₂}`). -/
lemma k42_half1_one_VM
    (Q W : Block13) (q₁ q₂ qa qb : Fin 13) (hq12 : q₁ ≠ q₂) (hqab : qa ≠ qb)
    (hqeq : ({qa, qb} : Block13) = {q₁, q₂})
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hqaW : qa ∉ W) (hqbW : qb ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hQ6 : Q.card = 6)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card)
    (hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card)
    (hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card)
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (hdqa : (EQQ.filter fun e => qa ∈ e).card + (Forb7 qa).card ≤ 6)
    (hdqb : (EQQ.filter fun e => qb ∈ e).card + (Forb7 qb).card ≤ 6)
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hList7_pos : ∀ e ∈ EQQ \ M, 1 ≤ (k42List7 Forb7 e).card)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (hqanVM : qa ∉ M.biUnion id) (hqbVM : qb ∈ M.biUnion id) :
    let Eq_rem := (EQQ.filter fun e => ¬ e ⊆ W) \ M
    ∃ col : Block13 → Fin 7,
      (∀ e ∈ Eq_rem, ∀ x ∈ e, col e ∉ Forb7 x) ∧
      (∀ e₁ ∈ Eq_rem, ∀ e₂ ∈ Eq_rem, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  intro Eq_rem
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  have hqa_q : qa ∈ ({q₁, q₂} : Block13) := hqeq ▸ mem_insert_self _ _
  have hqb_q : qb ∈ ({q₁, q₂} : Block13) := hqeq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hqmem : ∀ t, t = q₁ ∨ t = q₂ ↔ t = qa ∨ t = qb := fun t => by
    have := congrArg (fun S : Block13 => t ∈ S) hqeq.symm; simpa using this
  have hQ_ab : Q = insert qa (insert qb W) := by
    ext t; simp only [hQ_eq, mem_insert]; have := hqmem t; tauto
  obtain ⟨mb, hmbM, hqb_mb⟩ := mem_biUnion.mp hqbVM
  obtain ⟨a, b, hab, hmb_ab⟩ := card_eq_two.mp (hEQQ2 mb (hMsub hmbM))
  have hex_x0 : ∃ x0, x0 ≠ qb ∧ mb = {qb, x0} := by
    rcases (by simpa [hmb_ab] using hqb_mb : qb = a ∨ qb = b) with rfl | rfl
    · exact ⟨b, hab.symm, hmb_ab⟩
    · exact ⟨a, hab, hmb_ab.trans (pair_comm _ _)⟩
  obtain ⟨x0, hx0ne, hmb_eq⟩ := hex_x0
  have hx0Q : x0 ∈ Q := hEQQsub mb (hMsub hmbM) (hmb_eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hx0_ne_qa : x0 ≠ qa := fun h => hqanVM (mem_biUnion.mpr ⟨mb, hmbM, hmb_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  have hx0W : x0 ∈ W := by rw [hQ_ab] at hx0Q; simpa [hx0_ne_qa, hx0ne] using hx0Q
  have hqa_edges : ∀ e ∈ EQQ, qa ∈ e → e = {qa, qb} ∨ e = {qa, x0} := by
    intro e heEQQ hqa_e
    obtain ⟨x, hxe, hxne, hxVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      e heEQQ qa hqa_e hqanVM
    have he_eq : e = {qa, x} := (eq_of_subset_of_card_le (insert_subset hqa_e (singleton_subset_iff.mpr hxe))
      (by rw [card_pair hxne.symm, hEQQ2 e heEQQ])).symm
    obtain ⟨mx, hmxM, hxmx⟩ := mem_biUnion.mp hxVM
    by_cases hmx_eq : mx = mb
    · subst hmx_eq; rw [hmb_eq] at hxmx
      rcases (by simpa using hxmx : x = qb ∨ x = x0) with rfl | rfl
      · exact Or.inl he_eq
      · exact Or.inr he_eq
    · exfalso
      have hmxW : mx ⊆ W := fun z hzm => by
        have hzQ := hEQQsub mx (hMsub hmxM) hzm
        have hzVM : z ∈ VM := mem_biUnion.mpr ⟨mx, hmxM, hzm⟩
        rw [hQ_ab] at hzQ
        rcases mem_insert.mp hzQ with rfl | hz'
        · exact absurd hzVM hqanVM
        · rcases mem_insert.mp hz' with rfl | hw
          · exact absurd hzm (disjoint_left.mp (hMmatch mb hmbM mx hmxM (Ne.symm hmx_eq)) hqb_mb)
          · exact hw
      obtain ⟨u, v, huv, hmxuv⟩ := card_eq_two.mp (hEQQ2 mx (hMsub hmxM))
      have hex_y : ∃ y, x ≠ y ∧ mx = {x, y} := by
        rcases (by simpa [hmxuv] using hxmx : x = u ∨ x = v) with rfl | rfl
        · exact ⟨v, huv, hmxuv⟩
        · exact ⟨u, huv.symm, hmxuv.trans (pair_comm _ _)⟩
      obtain ⟨y, hxy, hmx_eq'⟩ := hex_y
      have hmx_nB1 : mx ∉ B1 := fun h1 =>
        k42_no_qout_WB1 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hQ6 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3
          hExt_lin hExt_disj_EQQ hcovQ Forb7 hForbW_card hForbq1_card hForbq2_card hdW_tight
          M hMsub hMmatch hB7_hits_q hM_max qa hqa_q hqanVM x y hxy (he_eq ▸ heEQQ) (hmx_eq' ▸ hmxM) (hmx_eq' ▸ hmxW)
          (hmx_eq' ▸ (mem_filter.mp h1).2)
      have hmx_nB7 : mx ∉ B7 := fun h7 => by
        obtain ⟨z, hz⟩ := hB7_hits_q mx (hMsub hmxM) (mem_filter.mp h7).2
        have hzW := hmxW (mem_inter.mp hz).1
        rcases (by simpa using (mem_inter.mp hz).2 : z = q₁ ∨ z = q₂) with rfl | rfl <;> contradiction
      have henM : e ∉ M := fun h => hqanVM (mem_biUnion.mpr ⟨e, h, hqa_e⟩)
      have hdj_er : ∀ m' ∈ M.erase mx, Disjoint e m' := fun m' hm' => disjoint_left.mpr fun z hze hzm' => by
        rw [he_eq] at hze
        rcases (by simpa using hze : z = qa ∨ z = x) with rfl | rfl
        · exact hqanVM (mem_biUnion.mpr ⟨m', mem_of_mem_erase hm', hzm'⟩)
        · exact disjoint_left.mp (hMmatch mx hmxM m' (mem_of_mem_erase hm') (mem_erase.mp hm').1.symm) hxmx hzm'
      have hsw := k42_swap_M q₁ q₂ EQQ M Forb7 hMsub hMmatch hM_max mx hmxM e heEQQ henM hdj_er
      have hVMq1 : (VM ∩ {q₁, q₂}).card = 1 := by
        have heq : VM ∩ {q₁, q₂} = {qb} := by
          ext z; simp only [mem_inter, mem_singleton, ← hqeq, mem_insert]
          exact ⟨by rintro ⟨hzV, rfl | rfl⟩; exact absurd hzV hqanVM; rfl, by rintro rfl; exact ⟨hqbVM, Or.inr rfl⟩⟩
        rw [heq, card_singleton]
      have hM'q2 : (((insert e (M.erase mx)).biUnion id) ∩ {q₁, q₂}).card = 2 := by
        have hsub : ({qa, qb} : Block13) ⊆ ((insert e (M.erase mx)).biUnion id) ∩ {q₁, q₂} :=
          insert_subset (mem_inter.mpr ⟨mem_biUnion.mpr ⟨e, mem_insert_self _ _, hqa_e⟩, hqa_q⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨mb, mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hmx_eq, hmbM⟩), hqb_mb⟩, hqb_q⟩))
        have hle : (((insert e (M.erase mx)).biUnion id) ∩ {q₁, q₂}).card ≤ 2 :=
          (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
        have hge := card_le_card hsub; rw [card_pair hqab] at hge; omega
      dsimp only [VM, B7, B1] at hsw hmx_nB7 hmx_nB1 hVMq1
      rw [if_neg hmx_nB7, if_neg hmx_nB1, hVMq1, hM'q2] at hsw; omega
  let Hqb := Eq_rem.filter fun e => qb ∈ e ∧ qa ∉ e
  have hHqb_shape : ∀ e ∈ Hqb, ∃ w ∈ W, e = {qb, w} := fun e he => by
    obtain ⟨heR, hqb_e, hqan_e⟩ := mem_filter.mp he
    have heEQQ := (mem_filter.mp (mem_sdiff.mp heR).1).1
    obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (hEQQ2 e heEQQ)
    have hex : ∃ w, w ≠ qb ∧ e = {qb, w} := by
      rcases (by simpa [heuv] using hqb_e : qb = u ∨ qb = v) with rfl | rfl
      · exact ⟨v, huv.symm, heuv⟩
      · exact ⟨u, huv, heuv.trans (pair_comm _ _)⟩
    obtain ⟨w, hwnb, heqw⟩ := hex
    have hwQ : w ∈ Q := hEQQsub e heEQQ (heqw ▸ mem_insert_of_mem (mem_singleton_self _))
    have hwna : w ≠ qa := fun h => hqan_e (heqw ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hwW : w ∈ W := by rw [hQ_ab] at hwQ; simpa [hwna, hwnb] using hwQ
    exact ⟨w, hwW, heqw⟩
  have hHqb_disj_x0 : ∀ e ∈ Hqb, Disjoint ({qa, x0} : Block13) e := fun e he => by
    obtain ⟨w, hwW, heqw⟩ := hHqb_shape e he
    have hwnx0 : w ≠ x0 := fun h => (mem_sdiff.mp (mem_filter.mp he).1).2 (by rw [heqw, h, ← hmb_eq]; exact hmbM)
    refine disjoint_left.mpr fun z h1 h2 => ?_
    rw [heqw] at h2
    rcases (by simpa using h1 : z = qa ∨ z = x0) with rfl | rfl <;>
      rcases (by simpa using h2 : _ = qb ∨ _ = w) with h | h
    · exact hqab h
    · exact hqaW (h ▸ hwW)
    · exact hx0ne h
    · exact hwnx0 h.symm
  have hEq_rem_part : ∀ e ∈ Eq_rem, e = {qa, qb} ∨ e = {qa, x0} ∨ e ∈ Hqb := fun e he => by
    by_cases hqa_e : qa ∈ e
    · rcases hqa_edges e (mem_filter.mp (mem_sdiff.mp he).1).1 hqa_e with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · right; right; refine mem_filter.mpr ⟨he, ?_, hqa_e⟩
      have heEQQ := (mem_filter.mp (mem_sdiff.mp he).1).1
      have hnotW := (mem_filter.mp (mem_sdiff.mp he).1).2
      by_contra hqb_ne
      apply hnotW; intro z hze
      have hzQ := hEQQsub e heEQQ hze; rw [hQ_ab] at hzQ
      rcases mem_insert.mp hzQ with rfl | hz'
      · exact absurd hze hqa_e
      · rcases mem_insert.mp hz' with rfl | hw
        · exact absurd hze hqb_ne
        · exact hw
  have hHqb_deg_le : Hqb.card + 1 + (if ({qa, qb} : Block13) ∈ Eq_rem then 1 else 0) ≤ (EQQ.filter fun e => qb ∈ e).card := by
    by_cases h12 : ({qa, qb} : Block13) ∈ Eq_rem
    · rw [if_pos h12]
      have hsub : insert mb (insert {qa, qb} Hqb) ⊆ EQQ.filter fun e => qb ∈ e :=
        insert_subset (mem_filter.mpr ⟨hMsub hmbM, hqb_mb⟩)
          (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h12).1).1, mem_insert_of_mem (mem_singleton_self _)⟩)
            (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1, (mem_filter.mp he).2.1⟩))
      have h12nH : ({qa, qb} : Block13) ∉ Hqb := fun h => (mem_filter.mp h).2.2 (mem_insert_self _ _)
      have hmbn : mb ∉ insert ({qa, qb} : Block13) Hqb := fun h => by
        rcases mem_insert.mp h with rfl | h'
        · exact (mem_sdiff.mp h12).2 hmbM
        · exact (mem_sdiff.mp (mem_filter.mp h').1).2 hmbM
      have hc := card_le_card hsub; rw [card_insert_of_notMem hmbn, card_insert_of_notMem h12nH] at hc; omega
    · rw [if_neg h12, add_zero]
      have hsub : insert mb Hqb ⊆ EQQ.filter fun e => qb ∈ e :=
        insert_subset (mem_filter.mpr ⟨hMsub hmbM, hqb_mb⟩)
          (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1, (mem_filter.mp he).2.1⟩)
      have hmbn : mb ∉ Hqb := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hmbM
      have hc := card_le_card hsub; rw [card_insert_of_notMem hmbn] at hc; omega
  by_cases h12_in : ({qa, qb} : Block13) ∈ Eq_rem
  · have h12E : ({qa, qb} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp h12_in).1).1
    have h12nM : ({qa, qb} : Block13) ∉ M := (mem_sdiff.mp h12_in).2
    have hdj_er : ∀ m' ∈ M.erase mb, Disjoint ({qa, qb} : Block13) m' := fun m' hm' => disjoint_left.mpr fun z hz1 hzm' => by
      rcases (by simpa using hz1 : z = qa ∨ z = qb) with rfl | rfl
      · exact hqanVM (mem_biUnion.mpr ⟨m', mem_of_mem_erase hm', hzm'⟩)
      · exact disjoint_left.mp (hMmatch mb hmbM m' (mem_of_mem_erase hm') (mem_erase.mp hm').1.symm) hqb_mb hzm'
    have hsw := k42_swap_M q₁ q₂ EQQ M Forb7 hMsub hMmatch hM_max mb hmbM {qa, qb} h12E h12nM hdj_er
    have hVMq1 : (VM ∩ {q₁, q₂}).card = 1 := by
      have heq : VM ∩ {q₁, q₂} = {qb} := by
        ext z; simp only [mem_inter, mem_singleton, ← hqeq, mem_insert]
        exact ⟨by rintro ⟨hzV, rfl | rfl⟩; exact absurd hzV hqanVM; rfl, by rintro rfl; exact ⟨hqbVM, Or.inr rfl⟩⟩
      rw [heq, card_singleton]
    have hM'q2 : (((insert ({qa, qb} : Block13) (M.erase mb)).biUnion id) ∩ {q₁, q₂}).card = 2 := by
      have hsub : ({qa, qb} : Block13) ⊆ ((insert ({qa, qb} : Block13) (M.erase mb)).biUnion id) ∩ {q₁, q₂} :=
        insert_subset (mem_inter.mpr ⟨mem_biUnion.mpr ⟨{qa, qb}, mem_insert_self _ _, mem_insert_self _ _⟩, hqa_q⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨{qa, qb}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩, hqb_q⟩))
      have hle : (((insert ({qa, qb} : Block13) (M.erase mb)).biUnion id) ∩ {q₁, q₂}).card ≤ 2 :=
        (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
      have hge := card_le_card hsub; rw [card_pair hqab] at hge; omega
    dsimp only [VM, B7, B1] at hsw hVMq1
    rw [hVMq1, hM'q2] at hsw
    have hmb_01 : mb ∈ B7 ∨ mb ∈ B1 := by
      by_contra hnot; push Not at hnot
      dsimp only [B7, B1] at hnot
      rw [if_neg hnot.1, if_neg hnot.2] at hsw; omega
    have hex_c01 : ∃ c0 ∈ k42List7 Forb7 {qa, qb}, ({qa, x0} : Block13) ∈ Eq_rem → ∃ c1 ∈ k42List7 Forb7 {qa, x0}, c1 ≠ c0 := by
      by_cases hx0_in : ({qa, x0} : Block13) ∈ Eq_rem
      · have hx0E : ({qa, x0} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp hx0_in).1).1
        have hne_ax : ({qa, qb} : Block13) ≠ {qa, x0} := fun h => by
          have : qb ∈ ({qa, x0} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using this : qb = qa ∨ qb = x0) with h' | h'; exact hqab h'.symm; exact hx0ne h'.symm
        have hdqa_ge2 : 2 ≤ (EQQ.filter fun e => qa ∈ e).card := by
          have hsub : ({({qa, qb} : Block13), {qa, x0}} : Finset Block13) ⊆ EQQ.filter fun e => qa ∈ e :=
            insert_subset (mem_filter.mpr ⟨h12E, mem_insert_self _ _⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx0E, mem_insert_self _ _⟩))
          have := card_le_card hsub; rwa [card_pair hne_ax] at this
        have hAvqa_ge3 : 3 ≤ (Finset.univ \ Forb7 qa).card := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hU_ge2 : 2 ≤ (k42List7 Forb7 {qa, qb} ∪ k42List7 Forb7 {qa, x0}).card := by
          have hsub : (Finset.univ \ Forb7 qa) \ (Forb7 qb ∩ Forb7 x0) ⊆ k42List7 Forb7 {qa, qb} ∪ k42List7 Forb7 {qa, x0} := fun c hc => by
            obtain ⟨hcA, hcn⟩ := mem_sdiff.mp hc
            by_cases hb : c ∈ Forb7 qb
            · exact mem_union_right _ (by rw [k42List7_pair]; exact mem_sdiff.mpr ⟨hcA, fun hx => hcn (mem_inter.mpr ⟨hb, hx⟩)⟩)
            · exact mem_union_left _ (by rw [k42List7_pair]; exact mem_sdiff.mpr ⟨hcA, hb⟩)
          have h1 := card_sdiff_add_card_inter (Finset.univ \ Forb7 qa) (Forb7 qb ∩ Forb7 x0)
          have h2 : ((Finset.univ \ Forb7 qa) ∩ (Forb7 qb ∩ Forb7 x0)).card ≤ 1 :=
            (card_le_card inter_subset_right).trans (hinter_qw1 qb hqb_q x0 hx0W (hmb_eq ▸ hMsub hmbM))
          have := card_le_card hsub; omega
        have hL12_pos : 1 ≤ (k42List7 Forb7 {qa, qb}).card := hList7_pos {qa, qb} (mem_sdiff.mpr ⟨h12E, h12nM⟩)
        have hLx0_pos : 1 ≤ (k42List7 Forb7 {qa, x0}).card := hList7_pos {qa, x0} (mem_sdiff.mpr ⟨hx0E, (mem_sdiff.mp hx0_in).2⟩)
        by_cases hL12_ge2 : 2 ≤ (k42List7 Forb7 {qa, qb}).card
        · obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (k42List7 Forb7 {qa, x0}).card)
          obtain ⟨c0, hc0⟩ := card_pos.mp (by
            have : (k42List7 Forb7 {qa, qb}).card - 1 ≤ ((k42List7 Forb7 {qa, qb}).erase c1).card := by
              by_cases h : c1 ∈ k42List7 Forb7 {qa, qb}; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
            omega : 0 < ((k42List7 Forb7 {qa, qb}).erase c1).card)
          exact ⟨c0, mem_of_mem_erase hc0, fun _ => ⟨c1, hc1, (mem_erase.mp hc0).1.symm⟩⟩
        · obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (k42List7 Forb7 {qa, qb}).card)
          have hL12_eq1 : k42List7 Forb7 {qa, qb} = {c0} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc0) (by rw [card_singleton]; omega)).symm
          obtain ⟨c1, hc1⟩ := card_pos.mp (by
            have hsub : (k42List7 Forb7 {qa, qb} ∪ k42List7 Forb7 {qa, x0}).erase c0 ⊆ (k42List7 Forb7 {qa, x0}).erase c0 := fun c hc => by
              rcases mem_union.mp (mem_of_mem_erase hc) with h1 | h2
              · exact absurd (mem_singleton.mp (hL12_eq1 ▸ h1)) (mem_erase.mp hc).1
              · exact mem_erase.mpr ⟨(mem_erase.mp hc).1, h2⟩
            have hge1 : 1 ≤ ((k42List7 Forb7 {qa, qb} ∪ k42List7 Forb7 {qa, x0}).erase c0).card := by
              rw [card_erase_of_mem (mem_union_left _ hc0)]; omega
            exact hge1.trans (card_le_card hsub))
          exact ⟨c0, hc0, fun _ => ⟨c1, mem_of_mem_erase hc1, (mem_erase.mp hc1).1⟩⟩
      · obtain ⟨c0, hc0⟩ := card_pos.mp (by have := hList7_pos {qa, qb} (mem_sdiff.mpr ⟨h12E, h12nM⟩); omega : 0 < (k42List7 Forb7 {qa, qb}).card)
        exact ⟨c0, hc0, fun h => absurd h hx0_in⟩
    obtain ⟨c0, hc0L, hc1_spec⟩ := hex_c01
    have hc0_nqa : c0 ∉ Forb7 qa := (mem_sdiff.mp (mem_sdiff.mp (k42List7_pair Forb7 qa qb ▸ hc0L)).1).2
    have hc0_nqb : c0 ∉ Forb7 qb := (mem_sdiff.mp (k42List7_pair Forb7 qa qb ▸ hc0L)).2
    let Avqb := (Finset.univ \ Forb7 qb).erase c0
    have hAvqb : Hqb.card + 1 ≤ Avqb.card := by
      rw [if_pos h12_in] at hHqb_deg_le
      dsimp only [Avqb]; rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hc0_nqb⟩), card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    have hL1_Hqb : ∀ e ∈ Hqb, ∀ w ∈ W, e = {qb, w} → 1 ≤ (Avqb \ Forb7 w).card := fun e he w hwW heqw => by
      have hpos : 1 ≤ Hqb.card := card_pos.mpr ⟨e, he⟩
      rw [if_pos h12_in] at hHqb_deg_le
      have hFqb_le3 : (Forb7 qb).card ≤ 3 := by omega
      have hwnx0 : w ≠ x0 := fun h => (mem_sdiff.mp (mem_filter.mp he).1).2 (by rw [heqw, h, ← hmb_eq]; exact hmbM)
      have hL_ge2 : 2 ≤ (k42List7 Forb7 {qb, w}).card := by
        by_contra hlt
        rcases hmb_01 with h7 | h1
        · exact k42_at_most_one_B01 W Forb7 hinterW qb hFqb_le3 x0 hx0W w hwW hwnx0.symm
            (by rw [← hmb_eq, (mem_filter.mp h7).2]; omega) (by omega)
        · exact k42_at_most_one_B01 W Forb7 hinterW qb hFqb_le3 x0 hx0W w hwW hwnx0.symm
            (by rw [← hmb_eq, (mem_filter.mp h1).2]) (by omega)
      have heq : Avqb \ Forb7 w = (k42List7 Forb7 {qb, w}).erase c0 := by
        ext c; simp only [Avqb, k42List7_pair, mem_sdiff, mem_erase, mem_univ, true_and]; tauto
      rw [heq]
      by_cases hc : c0 ∈ k42List7 Forb7 {qb, w}
      · rw [card_erase_of_mem hc]; omega
      · rw [erase_eq_of_notMem hc]; omega
    obtain ⟨colS, hS_av, hS_p⟩ := color_star_W_hall qb W hqbW Hqb hHqb_shape Avqb Forb7 hAvqb hL1_Hqb hinterW
    let c1_val : Fin 7 := if h : ({qa, x0} : Block13) ∈ Eq_rem then Classical.choose (hc1_spec h) else c0
    have hc1_ok : ∀ h : ({qa, x0} : Block13) ∈ Eq_rem, c1_val ∈ k42List7 Forb7 {qa, x0} ∧ c1_val ≠ c0 := fun h => by
      dsimp only [c1_val]; rw [dif_pos h]; exact Classical.choose_spec (hc1_spec h)
    refine ⟨fun e => if e = {qa, qb} then c0 else if e = {qa, x0} then c1_val else colS e, fun e he x hxe => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
    · dsimp only; split_ifs with h1 h2
      · rw [h1] at hxe; rcases (by simpa using hxe : x = qa ∨ x = qb) with rfl | rfl <;> assumption
      · exact (mem_filter.mp (hc1_ok (h2 ▸ he)).1).2 x (h2 ▸ hxe)
      · have heH : e ∈ Hqb := (hEq_rem_part e he).resolve_left h1 |>.resolve_left h2
        obtain ⟨w, hwW, heqw⟩ := hHqb_shape e heH
        have hc := hS_av e heH w hwW heqw
        rw [heqw] at hxe
        rcases (by simpa using hxe : x = qb ∨ x = w) with rfl | rfl
        · exact (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp hc).1)).2
        · exact (mem_sdiff.mp hc).2
    · dsimp only
      have hS_ne_c0 : ∀ e ∈ Hqb, colS e ≠ c0 := fun e he => by
        obtain ⟨w, hwW, heqw⟩ := hHqb_shape e he
        exact (mem_erase.mp (mem_sdiff.mp (hS_av e he w hwW heqw)).1).1
      by_cases h11 : e₁ = {qa, qb}
      · have h21 : e₂ ≠ {qa, qb} := h11 ▸ hne.symm
        rw [if_pos h11, if_neg h21]
        by_cases h22 : e₂ = {qa, x0}
        · rw [if_pos h22]; exact (hc1_ok (h22 ▸ h2)).2.symm
        · rw [if_neg h22]; exact (hS_ne_c0 e₂ ((hEq_rem_part e₂ h2).resolve_left h21 |>.resolve_left h22)).symm
      · by_cases h21 : e₂ = {qa, qb}
        · rw [if_neg h11, if_pos h21]
          by_cases h12 : e₁ = {qa, x0}
          · rw [if_pos h12]; exact (hc1_ok (h12 ▸ h1)).2
          · rw [if_neg h12]; exact hS_ne_c0 e₁ ((hEq_rem_part e₁ h1).resolve_left h11 |>.resolve_left h12)
        · rw [if_neg h11, if_neg h21]
          by_cases h12 : e₁ = {qa, x0}
          · have h22 : e₂ ≠ {qa, x0} := h12 ▸ hne.symm
            exfalso; exact disjoint_left.mp (hHqb_disj_x0 e₂ ((hEq_rem_part e₂ h2).resolve_left h21 |>.resolve_left h22))
              (h12 ▸ (mem_inter.mp hint.choose_spec).1) (mem_inter.mp hint.choose_spec).2
          · by_cases h22 : e₂ = {qa, x0}
            · exfalso; exact disjoint_left.mp (hHqb_disj_x0 e₁ ((hEq_rem_part e₁ h1).resolve_left h11 |>.resolve_left h12))
                (h22 ▸ (mem_inter.mp hint.choose_spec).2) (mem_inter.mp hint.choose_spec).1
            · rw [if_neg h12, if_neg h22]
              exact hS_p e₁ ((hEq_rem_part e₁ h1).resolve_left h11 |>.resolve_left h12)
                e₂ ((hEq_rem_part e₂ h2).resolve_left h21 |>.resolve_left h22) hne
  · let Avqb := Finset.univ \ Forb7 qb
    have hAvqb : Hqb.card + 1 ≤ Avqb.card := by
      rw [if_neg h12_in, add_zero] at hHqb_deg_le
      dsimp only [Avqb]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    have hL1_Hqb : ∀ e ∈ Hqb, ∀ w ∈ W, e = {qb, w} → 1 ≤ (Avqb \ Forb7 w).card := fun e he w _ heqw => by
      rw [← k42List7_pair, ← heqw]
      exact hList7_pos e (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1, (mem_sdiff.mp (mem_filter.mp he).1).2⟩)
    obtain ⟨colS, hS_av, hS_p⟩ := color_star_W_hall qb W hqbW Hqb hHqb_shape Avqb Forb7 hAvqb hL1_Hqb hinterW
    have hex_c1 : ({qa, x0} : Block13) ∈ Eq_rem → (k42List7 Forb7 {qa, x0}).Nonempty := fun h =>
      card_pos.mp (by have := hList7_pos {qa, x0} (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩); omega)
    let c1_val : Fin 7 := if h : ({qa, x0} : Block13) ∈ Eq_rem then Classical.choose (hex_c1 h) else 0
    have hc1_ok : ∀ h : ({qa, x0} : Block13) ∈ Eq_rem, c1_val ∈ k42List7 Forb7 {qa, x0} := fun h => by
      dsimp only [c1_val]; rw [dif_pos h]; exact Classical.choose_spec (hex_c1 h)
    refine ⟨fun e => if e = {qa, x0} then c1_val else colS e, fun e he x hxe => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
    · dsimp only; by_cases hax : e = {qa, x0}
      · rw [if_pos hax]; exact (mem_filter.mp (hc1_ok (hax ▸ he))).2 x (hax ▸ hxe)
      · rw [if_neg hax]
        have heH : e ∈ Hqb := (hEq_rem_part e he).resolve_left (fun h => h12_in (h ▸ he)) |>.resolve_left hax
        obtain ⟨w, hwW, heqw⟩ := hHqb_shape e heH
        have hc := hS_av e heH w hwW heqw
        rw [heqw] at hxe
        rcases (by simpa using hxe : x = qb ∨ x = w) with rfl | rfl
        · exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2
        · exact (mem_sdiff.mp hc).2
    · dsimp only; by_cases h1x : e₁ = {qa, x0} <;> by_cases h2x : e₂ = {qa, x0}
      · exact absurd (h1x.trans h2x.symm) hne
      · exfalso; exact disjoint_left.mp (hHqb_disj_x0 e₂ ((hEq_rem_part e₂ h2).resolve_left (fun h => h12_in (h ▸ h2)) |>.resolve_left h2x))
          (h1x ▸ (mem_inter.mp hint.choose_spec).1) (mem_inter.mp hint.choose_spec).2
      · exfalso; exact disjoint_left.mp (hHqb_disj_x0 e₁ ((hEq_rem_part e₁ h1).resolve_left (fun h => h12_in (h ▸ h1)) |>.resolve_left h1x))
          (h2x ▸ (mem_inter.mp hint.choose_spec).2) (mem_inter.mp hint.choose_spec).1
      · rw [if_neg h1x, if_neg h2x]
        exact hS_p e₁ ((hEq_rem_part e₁ h1).resolve_left (fun h => h12_in (h ▸ h1)) |>.resolve_left h1x)
          e₂ ((hEq_rem_part e₂ h2).resolve_left (fun h => h12_in (h ▸ h2)) |>.resolve_left h2x) hne

set_option maxHeartbeats 4800000 in
private lemma k42_half1_both_VM_q12
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hW4 : W.card = 4)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (_hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (_hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (c1 c2 : Fin 7) (hc12 : c1 ≠ c2)
    (cExt : Block13 → Fin 7)
    (hcExt_inj : Set.InjOn cExt (Ext : Set Block13))
    (hcExt_ne1 : ∀ D ∈ Ext, q₁ ∈ D → cExt D ≠ c1)
    (hcExt_ne2 : ∀ D ∈ Ext, q₂ ∈ D → cExt D ≠ c2)
    (hForbW_eq : ∀ w ∈ W, Forb7 w = (Ext.filter fun D => w ∈ D).image cExt)
    (hForbq1_eq : Forb7 q₁ = insert c1 ((Ext.filter fun D => q₁ ∈ D).image cExt))
    (hForbq2_eq : Forb7 q₂ = insert c2 ((Ext.filter fun D => q₂ ∈ D).image cExt))
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (hdq1 : (EQQ.filter fun e => q₁ ∈ e).card + (Forb7 q₁).card ≤ 6)
    (hdq2 : (EQQ.filter fun e => q₂ ∈ e).card + (Forb7 q₂).card ≤ 6)
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1)
    (hinter_qw2 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, (Forb7 q ∩ Forb7 w).card ≤ 2)
    (hinter_q12_edge : ({q₁, q₂} : Block13) ∈ EQQ → Forb7 q₁ ∩ Forb7 q₂ ⊆ {c1, c2})
    (hinter_q12_any : (Forb7 q₁ ∩ Forb7 q₂).card ≤ 3)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hList7_pos : ∀ e ∈ EQQ \ M, 1 ≤ (k42List7 Forb7 e).card)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (hq1VM : q₁ ∈ M.biUnion id) (hq2VM : q₂ ∈ M.biUnion id)
    (h12_in : ({q₁, q₂} : Block13) ∈ (EQQ.filter fun e => ¬ e ⊆ W) \ M) :
    let Eq_rem := (EQQ.filter fun e => ¬ e ⊆ W) \ M
    ∃ col : Block13 → Fin 7,
      (∀ e ∈ Eq_rem, ∀ x ∈ e, col e ∉ Forb7 x) ∧
      (∀ e₁ ∈ Eq_rem, ∀ e₂ ∈ Eq_rem, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  intro Eq_rem
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  have hQ6 : Q.card = 6 := by
    rw [hQ_eq, card_insert_of_notMem (by simp [hq12, hq1W]), card_insert_of_notMem hq2W, hW4]
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hM3 := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).2
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card := fun w hw => by
    rw [hForbW_eq w hw, card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]
  have hdW : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card + (Forb7 w).card ≤ 5 := fun w hw => by
    have := hdW_tight w hw; rw [hForbW_card w hw]; omega
  have hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card := by
    rw [hForbq1_eq, card_insert_of_notMem (fun h => by
      obtain ⟨D, hD, hDc⟩ := mem_image.mp h
      exact hcExt_ne1 D (mem_filter.mp hD).1 (mem_filter.mp hD).2 hDc),
      card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]; omega
  have hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card := by
    rw [hForbq2_eq, card_insert_of_notMem (fun h => by
      obtain ⟨D, hD, hDc⟩ := mem_image.mp h
      exact hcExt_ne2 D (mem_filter.mp hD).1 (mem_filter.mp hD).2 hDc),
      card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]; omega
  have hEq_shape : ∀ e ∈ EQQ.filter fun e => ¬ e ⊆ W, e = {q₁, q₂} ∨ ∃ w ∈ W, e = {q₁, w} ∨ e = {q₂, w} := fun e he => by
    have heEQQ := (mem_filter.mp he).1; have hnotW := (mem_filter.mp he).2
    obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (hEQQ2 e heEQQ)
    have haQ := hEQQsub e heEQQ (heab ▸ mem_insert_self _ _)
    have hbQ := hEQQsub e heEQQ (heab ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [hQ_eq] at haQ hbQ
    rcases mem_insert.mp haQ with rfl | ha' <;> rcases mem_insert.mp hbQ with rfl | hb'
    · exact absurd rfl hab
    · rcases mem_insert.mp hb' with rfl | hbW; exact Or.inl heab; exact Or.inr ⟨b, hbW, Or.inl heab⟩
    · rcases mem_insert.mp ha' with rfl | haW; exact Or.inl (heab.trans (pair_comm _ _)); exact Or.inr ⟨a, haW, Or.inl (heab.trans (pair_comm _ _))⟩
    · rcases mem_insert.mp ha' with rfl | haW <;> rcases mem_insert.mp hb' with rfl | hbW
      · exact absurd rfl hab
      · exact Or.inr ⟨b, hbW, Or.inr heab⟩
      · exact Or.inr ⟨a, haW, Or.inr (heab.trans (pair_comm _ _))⟩
      · exfalso; apply hnotW; intro x hx; rw [heab] at hx
        rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl <;> assumption
  let K24_rem : Finset Block13 := Eq_rem.erase {q₁, q₂}
  have hK24_shape : ∀ e ∈ K24_rem, ∃ w ∈ W, e = {q₁, w} ∨ e = {q₂, w} := fun e he => by
    rcases hEq_shape e (mem_sdiff.mp (mem_of_mem_erase he)).1 with h12 | hw
    · exact absurd h12 (mem_erase.mp he).1
    · exact hw
  have hdeg_q1_le : (K24_rem.filter fun e => q₁ ∈ e).card + 1 +
      (if ({q₁, q₂} : Block13) ∈ Eq_rem then 1 else 0) ≤ (EQQ.filter fun e => q₁ ∈ e).card := by
    obtain ⟨m1, hm1M, hq1m1⟩ := mem_biUnion.mp hq1VM
    by_cases h12 : ({q₁, q₂} : Block13) ∈ Eq_rem
    · rw [if_pos h12]
      have hsub : insert m1 (insert {q₁, q₂} (K24_rem.filter fun e => q₁ ∈ e)) ⊆ EQQ.filter fun e => q₁ ∈ e :=
        insert_subset (mem_filter.mpr ⟨hMsub hm1M, hq1m1⟩)
          (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h12).1).1, mem_insert_self _ _⟩)
            (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩))
      have h12nK : ({q₁, q₂} : Block13) ∉ K24_rem.filter fun e => q₁ ∈ e := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hm1n : m1 ∉ insert ({q₁, q₂} : Block13) (K24_rem.filter fun e => q₁ ∈ e) := fun h => by
        rcases mem_insert.mp h with rfl | h'; exact (mem_sdiff.mp h12).2 hm1M
        exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h').1)).2 hm1M
      have hc := card_le_card hsub; rw [card_insert_of_notMem hm1n, card_insert_of_notMem h12nK] at hc; omega
    · rw [if_neg h12, add_zero]
      have hsub : insert m1 (K24_rem.filter fun e => q₁ ∈ e) ⊆ EQQ.filter fun e => q₁ ∈ e :=
        insert_subset (mem_filter.mpr ⟨hMsub hm1M, hq1m1⟩)
          (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩)
      have hm1n : m1 ∉ K24_rem.filter fun e => q₁ ∈ e := fun h =>
        (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h).1)).2 hm1M
      have hc := card_le_card hsub; rw [card_insert_of_notMem hm1n] at hc; omega
  have hdeg_q2_le : (K24_rem.filter fun e => q₂ ∈ e).card + 1 +
      (if ({q₁, q₂} : Block13) ∈ Eq_rem then 1 else 0) ≤ (EQQ.filter fun e => q₂ ∈ e).card := by
    obtain ⟨m2, hm2M, hq2m2⟩ := mem_biUnion.mp hq2VM
    by_cases h12 : ({q₁, q₂} : Block13) ∈ Eq_rem
    · rw [if_pos h12]
      have hsub : insert m2 (insert {q₁, q₂} (K24_rem.filter fun e => q₂ ∈ e)) ⊆ EQQ.filter fun e => q₂ ∈ e :=
        insert_subset (mem_filter.mpr ⟨hMsub hm2M, hq2m2⟩)
          (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h12).1).1, mem_insert_of_mem (mem_singleton_self _)⟩)
            (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩))
      have h12nK : ({q₁, q₂} : Block13) ∉ K24_rem.filter fun e => q₂ ∈ e := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hm2n : m2 ∉ insert ({q₁, q₂} : Block13) (K24_rem.filter fun e => q₂ ∈ e) := fun h => by
        rcases mem_insert.mp h with rfl | h'; exact (mem_sdiff.mp h12).2 hm2M
        exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h').1)).2 hm2M
      have hc := card_le_card hsub; rw [card_insert_of_notMem hm2n, card_insert_of_notMem h12nK] at hc; omega
    · rw [if_neg h12, add_zero]
      have hsub : insert m2 (K24_rem.filter fun e => q₂ ∈ e) ⊆ EQQ.filter fun e => q₂ ∈ e :=
        insert_subset (mem_filter.mpr ⟨hMsub hm2M, hq2m2⟩)
          (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩)
      have hm2n : m2 ∉ K24_rem.filter fun e => q₂ ∈ e := fun h =>
        (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h).1)).2 hm2M
      have hc := card_le_card hsub; rw [card_insert_of_notMem hm2n] at hc; omega
  have h12EQQ : ({q₁, q₂} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp h12_in).1).1
  have h12nM : ({q₁, q₂} : Block13) ∉ M := (mem_sdiff.mp h12_in).2
  let L12 := k42List7 Forb7 {q₁, q₂}
  let bad_sing := L12.filter fun c => ∃ e ∈ K24_rem, k42List7 Forb7 e = {c}
  let bad_pair := L12.filter fun c => ∃ w ∈ W, ({q₁, w} : Block13) ∈ K24_rem ∧ ({q₂, w} : Block13) ∈ K24_rem ∧
    (k42List7 Forb7 {q₁, w} ∪ k42List7 Forb7 {q₂, w}).card ≤ 2 ∧ c ∈ k42List7 Forb7 {q₁, w} ∪ k42List7 Forb7 {q₂, w}
  have hex_c0 : (L12 \ (bad_sing ∪ bad_pair)).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have hcov_L12 : L12 ⊆ bad_sing ∪ bad_pair := sdiff_eq_empty_iff_subset.mp hempty
    have hL12_le : L12.card ≤ (bad_sing ∪ bad_pair).card := card_le_card hcov_L12
    by_cases hbp : bad_pair.Nonempty
    · obtain ⟨cb, hcb⟩ := hbp
      obtain ⟨_, w0, hw0W, h1w0, h2w0, hUle2, _⟩ := mem_filter.mp hcb
      have h1w0E : ({q₁, w0} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1w0)).1).1
      have h2w0E : ({q₂, w0} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2w0)).1).1
      have hdw0_ge2 : 2 ≤ (EQQ.filter fun e => w0 ∈ e).card := by
        have hne : ({q₁, w0} : Block13) ≠ {q₂, w0} := fun h => by
          have : q₁ ∈ ({q₂, w0} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : q₁ = q₂ ∨ q₁ = w0) with h' | h'; exact hq12 h'; exact hq1W (h' ▸ hw0W)
        have hsub : ({({q₁, w0} : Block13), {q₂, w0}} : Finset Block13) ⊆ EQQ.filter fun e => w0 ∈ e :=
          insert_subset (mem_filter.mpr ⟨h1w0E, mem_insert_of_mem (mem_singleton_self _)⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2w0E, mem_insert_of_mem (mem_singleton_self _)⟩))
        have := card_le_card hsub; rwa [card_pair hne] at this
      have hFw0_le3 : (Forb7 w0).card ≤ 3 := by have := hdW w0 hw0W; omega
      have hFq12_le2 : (Forb7 q₁ ∩ Forb7 q₂).card ≤ 2 :=
        (card_le_card (hinter_q12_edge h12EQQ)).trans (by rw [card_pair hc12])
      have hU_eq : k42List7 Forb7 {q₁, w0} ∪ k42List7 Forb7 {q₂, w0} = Finset.univ \ ((Forb7 q₁ ∩ Forb7 q₂) ∪ Forb7 w0) := by
        ext c; simp only [k42List7_pair, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]; tauto
      rw [hU_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hUle2
      have hcu := card_union_add_card_inter (Forb7 q₁ ∩ Forb7 q₂) (Forb7 w0)
      have hFq12_eq2 : (Forb7 q₁ ∩ Forb7 q₂).card = 2 := by omega
      have hFw0_eq3 : (Forb7 w0).card = 3 := by omega
      have hFq12_eq : Forb7 q₁ ∩ Forb7 q₂ = {c1, c2} :=
        eq_of_subset_of_card_le (hinter_q12_edge h12EQQ) (by rw [card_pair hc12, hFq12_eq2])
      have hc2_q1 : c2 ∈ Forb7 q₁ := (mem_inter.mp (hFq12_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hc1_q2 : c1 ∈ Forb7 q₂ := (mem_inter.mp (hFq12_eq.symm ▸ mem_insert_self _ _)).2
      rw [hForbq1_eq] at hc2_q1; rw [hForbq2_eq] at hc1_q2
      obtain ⟨D2, hD2f, hD2c⟩ := mem_image.mp ((mem_insert.mp hc2_q1).resolve_left hc12.symm)
      obtain ⟨D1, hD1f, hD1c⟩ := mem_image.mp ((mem_insert.mp hc1_q2).resolve_left hc12)
      have hD2E := (mem_filter.mp hD2f).1; have hq1D2 := (mem_filter.mp hD2f).2
      have hD1E := (mem_filter.mp hD1f).1; have hq2D1 := (mem_filter.mp hD1f).2
      have hD12_ne : D1 ≠ D2 := fun h => hc12 (hD1c.symm.trans ((congrArg cExt h).trans hD2c))
      have hExt_w0_3 : (Ext.filter fun D => w0 ∈ D).card = 3 := by rw [← hForbW_card w0 hw0W, hFw0_eq3]
      have hD1_nEw0 : D1 ∉ Ext.filter fun D => w0 ∈ D := fun h =>
        hExt_disj_EQQ {q₂, w0} h2w0E D1 hD1E (insert_subset hq2D1 (singleton_subset_iff.mpr (mem_filter.mp h).2))
      have hD2_nEw0 : D2 ∉ Ext.filter fun D => w0 ∈ D := fun h =>
        hExt_disj_EQQ {q₁, w0} h1w0E D2 hD2E (insert_subset hq1D2 (singleton_subset_iff.mpr (mem_filter.mp h).2))
      let Ext5 : Finset Block13 := insert D1 (insert D2 (Ext.filter fun D => w0 ∈ D))
      have hExt5_sub : Ext5 ⊆ Ext := insert_subset hD1E (insert_subset hD2E (filter_subset _ _))
      have hExt5_card : Ext5.card = 5 := by
        dsimp only [Ext5]
        rw [card_insert_of_notMem (fun h => by rcases mem_insert.mp h with rfl | h'; exact hD12_ne rfl; exact hD1_nEw0 h'),
          card_insert_of_notMem hD2_nEw0, hExt_w0_3]
      have hExt_rem_le1 : (Ext \ Ext5).card ≤ 1 := by
        rw [card_sdiff_of_subset hExt5_sub, hExt5_card]; omega
      have hFq12_un_le3 : (Forb7 q₁ ∪ Forb7 q₂).card ≤ 3 := by
        have hsub : Forb7 q₁ ∪ Forb7 q₂ ⊆ {c1, c2} ∪ (Ext \ Ext5).image cExt := fun c hc => by
          rcases mem_union.mp hc with h1 | h2
          · rw [hForbq1_eq] at h1
            rcases mem_insert.mp h1 with rfl | h1'
            · exact mem_union_left _ (mem_insert_self _ _)
            · obtain ⟨D, hDf, rfl⟩ := mem_image.mp h1'
              by_cases hD5 : D ∈ Ext5
              · rcases mem_insert.mp hD5 with rfl | hD5'
                · exact mem_union_left _ (hD1c ▸ mem_insert_self _ _)
                · rcases mem_insert.mp hD5' with rfl | hDw0
                  · exact mem_union_left _ (hD2c ▸ mem_insert_of_mem (mem_singleton_self _))
                  · exfalso; exact hExt_disj_EQQ {q₁, w0} h1w0E D (mem_filter.mp hDf).1
                      (insert_subset (mem_filter.mp hDf).2 (singleton_subset_iff.mpr (mem_filter.mp hDw0).2))
              · exact mem_union_right _ (mem_image_of_mem cExt (mem_sdiff.mpr ⟨(mem_filter.mp hDf).1, hD5⟩))
          · rw [hForbq2_eq] at h2
            rcases mem_insert.mp h2 with rfl | h2'
            · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
            · obtain ⟨D, hDf, rfl⟩ := mem_image.mp h2'
              by_cases hD5 : D ∈ Ext5
              · rcases mem_insert.mp hD5 with rfl | hD5'
                · exact mem_union_left _ (hD1c ▸ mem_insert_self _ _)
                · rcases mem_insert.mp hD5' with rfl | hDw0
                  · exact mem_union_left _ (hD2c ▸ mem_insert_of_mem (mem_singleton_self _))
                  · exfalso; exact hExt_disj_EQQ {q₂, w0} h2w0E D (mem_filter.mp hDf).1
                      (insert_subset (mem_filter.mp hDf).2 (singleton_subset_iff.mpr (mem_filter.mp hDw0).2))
              · exact mem_union_right _ (mem_image_of_mem cExt (mem_sdiff.mpr ⟨(mem_filter.mp hDf).1, hD5⟩))
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
          have := (card_image_le (f := cExt) (s := Ext \ Ext5)).trans hExt_rem_le1
          rw [card_pair hc12]; omega))
      have hL12_ge4 : 4 ≤ L12.card := by
        have heq : L12 = Finset.univ \ (Forb7 q₁ ∪ Forb7 q₂) := by
          ext c; simp only [L12, k42List7_pair, mem_sdiff, mem_univ, true_and, mem_union]; tauto
        rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have hbp_sub : bad_pair ⊆ k42List7 Forb7 {q₁, w0} ∪ k42List7 Forb7 {q₂, w0} := fun c hc => by
        obtain ⟨_, w', hw'W, h1w', h2w', hUw'le2, hcU⟩ := mem_filter.mp hc
        by_cases hw' : w' = w0
        · exact hw' ▸ hcU
        · exfalso
          have h1w'E := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1w')).1).1
          have h2w'E := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2w')).1).1
          have hD1n : D1 ∉ Ext.filter fun D => w' ∈ D := fun h =>
            hExt_disj_EQQ {q₂, w'} h2w'E D1 hD1E (insert_subset hq2D1 (singleton_subset_iff.mpr (mem_filter.mp h).2))
          have hD2n : D2 ∉ Ext.filter fun D => w' ∈ D := fun h =>
            hExt_disj_EQQ {q₁, w'} h1w'E D2 hD2E (insert_subset hq1D2 (singleton_subset_iff.mpr (mem_filter.mp h).2))
          have hint_w'0 : ((Ext.filter fun D => w' ∈ D) ∩ (Ext.filter fun D => w0 ∈ D)).card ≤ 1 := by
            rw [Finset.card_le_one]; intro A hA B hB; by_contra hAB
            have hsub : ({w', w0} : Block13) ⊆ A ∩ B :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).1).2, (mem_filter.mp (mem_inter.mp hB).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).2).2, (mem_filter.mp (mem_inter.mp hB).2).2⟩))
            have hle := (card_le_card hsub).trans (hExt_lin A (mem_filter.mp (mem_inter.mp hA).1).1 B (mem_filter.mp (mem_inter.mp hB).1).1 hAB)
            rw [card_pair hw'] at hle; omega
          have hsub_w' : Ext.filter (fun D => w' ∈ D) ⊆ ((Ext.filter fun D => w' ∈ D) ∩ (Ext.filter fun D => w0 ∈ D)) ∪ (Ext \ Ext5) := fun D hD => by
            by_cases h5 : D ∈ Ext5
            · rcases mem_insert.mp h5 with rfl | h5'
              · exact absurd hD hD1n
              · rcases mem_insert.mp h5' with rfl | hDw0
                · exact absurd hD hD2n
                · exact mem_union_left _ (mem_inter.mpr ⟨hD, hDw0⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hD).1, h5⟩)
          have hFw'_le2 : (Forb7 w').card ≤ 2 := by
            rw [hForbW_card w' hw'W]
            exact (card_le_card hsub_w').trans ((card_union_le _ _).trans (by omega))
          have hUw'_eq : k42List7 Forb7 {q₁, w'} ∪ k42List7 Forb7 {q₂, w'} = Finset.univ \ ((Forb7 q₁ ∩ Forb7 q₂) ∪ Forb7 w') := by
            ext x; simp only [k42List7_pair, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]; tauto
          rw [hUw'_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hUw'le2
          have := card_union_le (Forb7 q₁ ∩ Forb7 q₂) (Forb7 w'); omega
      have hbs_sub : bad_sing ⊆ k42List7 Forb7 {q₁, w0} ∪ k42List7 Forb7 {q₂, w0} := fun c hc => by
        obtain ⟨_, e, heK, hLe⟩ := mem_filter.mp hc
        have heE := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase heK)).1).1
        have hkill_other : ∀ (qa qb : Fin 13) (Da Db : Block13) (w' : Fin 13),
            w' ∈ W → w' ≠ w0 → ({qa, w'} : Block13) ∈ EQQ → ({qa, w0} : Block13) ∈ EQQ → ({qa, qb} : Block13) ∈ EQQ →
            (Forb7 qa).card = 1 + (Ext.filter fun D => qa ∈ D).card → (Forb7 qa).card ≤ 3 →
            Da ∈ Ext → qb ∈ Da → Db ∈ Ext → qa ∈ Db → Da ≠ Db →
            Ext5 = insert Da (insert Db (Ext.filter fun D => w0 ∈ D)) →
            k42List7 Forb7 {qa, w'} = {c} → False := by
          intro qa qb Da Db w' hw'W hw'0 hqaw' hqaw0 hqaqb hFqa_c hFqa3 hDaE hqbDa hDbE hqaDb hDab hE5eq hLqa
          have hDbn : Db ∉ Ext.filter fun D => w' ∈ D := fun h =>
            hExt_disj_EQQ {qa, w'} hqaw' Db hDbE (insert_subset hqaDb (singleton_subset_iff.mpr (mem_filter.mp h).2))
          have hint_w'0 : ((Ext.filter fun D => w' ∈ D) ∩ (Ext.filter fun D => w0 ∈ D)).card ≤ 1 := by
            rw [Finset.card_le_one]; intro A hA B hB; by_contra hAB
            have hsub : ({w', w0} : Block13) ⊆ A ∩ B :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).1).2, (mem_filter.mp (mem_inter.mp hB).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).2).2, (mem_filter.mp (mem_inter.mp hB).2).2⟩))
            have hle := (card_le_card hsub).trans (hExt_lin A (mem_filter.mp (mem_inter.mp hA).1).1 B (mem_filter.mp (mem_inter.mp hB).1).1 hAB)
            rw [card_pair hw'0] at hle; omega
          have hsub_w' : Ext.filter (fun D => w' ∈ D) ⊆
              insert Da (((Ext.filter fun D => w' ∈ D) ∩ (Ext.filter fun D => w0 ∈ D)) ∪ (Ext \ Ext5)) := fun D hD => by
            by_cases h5 : D ∈ Ext5
            · rw [hE5eq] at h5
              rcases mem_insert.mp h5 with rfl | h5'
              · exact mem_insert_self _ _
              · rcases mem_insert.mp h5' with rfl | hDw0
                · exact absurd hD hDbn
                · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hD, hDw0⟩))
            · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hD).1, h5⟩))
          have hFw'_le3 : (Forb7 w').card ≤ 3 := by
            rw [hForbW_card w' hw'W]
            exact (card_le_card hsub_w').trans ((card_insert_le _ _).trans (by
              have := card_union_le ((Ext.filter fun D => w' ∈ D) ∩ (Ext.filter fun D => w0 ∈ D)) (Ext \ Ext5); omega))
          have hsum_le5 : (Forb7 qa).card + (Forb7 w').card ≤ 5 := by
            by_cases hFq3 : (Forb7 qa).card = 3
            · have hEqa2 : (Ext.filter fun D => qa ∈ D).card = 2 := by omega
              obtain ⟨D3, hD3⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hDbE, hqaDb⟩), hEqa2]; omega :
                0 < ((Ext.filter fun D => qa ∈ D).erase Db).card)
              have hD3_neb : D3 ≠ Db := (mem_erase.mp hD3).1
              have hD3E := (mem_filter.mp (mem_of_mem_erase hD3)).1
              have hqaD3 := (mem_filter.mp (mem_of_mem_erase hD3)).2
              have hD3n5 : D3 ∉ Ext5 := fun h5 => by
                rw [hE5eq] at h5
                rcases mem_insert.mp h5 with rfl | h5'
                · exact hExt_disj_EQQ {qa, qb} hqaqb D3 hD3E (insert_subset hqaD3 (singleton_subset_iff.mpr hqbDa))
                · rcases mem_insert.mp h5' with rfl | hDw0
                  · exact hD3_neb rfl
                  · exact hExt_disj_EQQ {qa, w0} hqaw0 D3 hD3E (insert_subset hqaD3 (singleton_subset_iff.mpr (mem_filter.mp hDw0).2))
              have hrem_eq : Ext \ Ext5 = {D3} :=
                (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hD3E, hD3n5⟩))
                  (by rw [card_singleton]; exact hExt_rem_le1)).symm
              have hD3n : D3 ∉ Ext.filter fun D => w' ∈ D := fun h =>
                hExt_disj_EQQ {qa, w'} hqaw' D3 hD3E (insert_subset hqaD3 (singleton_subset_iff.mpr (mem_filter.mp h).2))
              have hsub_w'2 : Ext.filter (fun D => w' ∈ D) ⊆
                  insert Da ((Ext.filter fun D => w' ∈ D) ∩ (Ext.filter fun D => w0 ∈ D)) := fun D hD => by
                by_cases h5 : D ∈ Ext5
                · rw [hE5eq] at h5
                  rcases mem_insert.mp h5 with rfl | h5'
                  · exact mem_insert_self _ _
                  · rcases mem_insert.mp h5' with rfl | hDw0
                    · exact absurd hD hDbn
                    · exact mem_insert_of_mem (mem_inter.mpr ⟨hD, hDw0⟩)
                · exact absurd ((mem_singleton.mp (hrem_eq ▸ mem_sdiff.mpr ⟨(mem_filter.mp hD).1, h5⟩)) ▸ hD) hD3n
              have hFw'_le2 : (Forb7 w').card ≤ 2 := by
                rw [hForbW_card w' hw'W]
                exact (card_le_card hsub_w'2).trans ((card_insert_le _ _).trans (by omega))
              omega
            · omega
          have h1 : (Finset.univ \ (Forb7 qa ∪ Forb7 w')).card = 1 := by
            have := congrArg Finset.card hLqa; rw [card_singleton] at this
            convert this using 2; ext x; simp only [k42List7_pair, mem_sdiff, mem_univ, true_and, mem_union]; tauto
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
          have := card_union_le (Forb7 qa) (Forb7 w'); omega
        obtain ⟨w', hw'W, rfl | rfl⟩ := hK24_shape e heK
        · by_cases hw' : w' = w0
          · subst hw'; exact mem_union_left _ (hLe.symm ▸ mem_singleton_self c)
          · exact absurd (hkill_other q₁ q₂ D1 D2 w' hw'W hw' heE h1w0E h12EQQ hForbq1_card
              ((card_le_card subset_union_left).trans hFq12_un_le3) hD1E hq2D1 hD2E hq1D2 hD12_ne rfl hLe) id
        · by_cases hw' : w' = w0
          · subst hw'; exact mem_union_right _ (hLe.symm ▸ mem_singleton_self c)
          · have hE5sw : Ext5 = insert D2 (insert D1 (Ext.filter fun D => w0 ∈ D)) := by
              ext D; simp only [Ext5, mem_insert]; tauto
            exact absurd (hkill_other q₂ q₁ D2 D1 w' hw'W hw' heE h2w0E (pair_comm q₂ q₁ ▸ h12EQQ) hForbq2_card
              ((card_le_card subset_union_right).trans hFq12_un_le3) hD2E hq1D2 hD1E hq2D1 hD12_ne.symm hE5sw hLe) id
      have htot_le2 : (bad_sing ∪ bad_pair).card ≤ 2 :=
        (card_le_card (union_subset hbs_sub hbp_sub)).trans
          (by rw [hU_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
      omega
    · rw [not_nonempty_iff_eq_empty] at hbp
      rw [hbp, union_empty] at hL12_le hcov_L12
      have hL12_pos : 1 ≤ L12.card := hList7_pos {q₁, q₂} (mem_sdiff.mpr ⟨h12EQQ, h12nM⟩)
      obtain ⟨cs, hcs⟩ := card_pos.mp (by omega : 0 < bad_sing.card)
      obtain ⟨hcsL12, es, hesK, hLes⟩ := mem_filter.mp hcs
      have hL12_ge2 : 2 ≤ L12.card := by
        by_contra hlt; have hL12_1 : L12.card = 1 := by omega
        have hL12_eq : L12 = {cs} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcsL12) (by rw [card_singleton]; omega)).symm
        have hcs_pair : cs ∈ (Finset.univ \ Forb7 q₁) \ Forb7 q₂ := k42List7_pair Forb7 q₁ q₂ ▸ hcsL12
        obtain ⟨ws, hwsW, rfl | rfl⟩ := hK24_shape es hesK
        · have hFq1_le3 : (Forb7 q₁).card ≤ 3 := by
            have hpos : 1 ≤ (K24_rem.filter fun e => q₁ ∈ e).card := card_pos.mpr ⟨{q₁, ws}, mem_filter.mpr ⟨hesK, mem_insert_self _ _⟩⟩
            rw [if_pos h12_in] at hdeg_q1_le; omega
          have hsub : (Finset.univ \ Forb7 q₁).erase cs ⊆ Forb7 q₂ ∩ Forb7 ws := fun x hx => by
            have hxne : x ≠ cs := (mem_erase.mp hx).1
            have hxn1 : x ∉ Forb7 q₁ := (mem_sdiff.mp (mem_of_mem_erase hx)).2
            refine mem_inter.mpr ⟨?_, ?_⟩
            · by_contra hxn2
              have hxL : x ∈ L12 := by change x ∈ k42List7 Forb7 {q₁, q₂}; rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxn1⟩, hxn2⟩
              rw [hL12_eq, mem_singleton] at hxL; exact hxne hxL
            · by_contra hxnW
              have hxL : x ∈ k42List7 Forb7 {q₁, ws} := by rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxn1⟩, hxnW⟩
              rw [hLes, mem_singleton] at hxL; exact hxne hxL
          have hge3 : 3 ≤ ((Finset.univ \ Forb7 q₁).erase cs).card := by
            rw [card_erase_of_mem (mem_sdiff.mp hcs_pair).1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hle2 := (card_le_card hsub).trans (hinter_qw2 q₂ (mem_insert_of_mem (mem_singleton_self _)) ws hwsW)
          omega
        · have hFq2_le3 : (Forb7 q₂).card ≤ 3 := by
            have hpos : 1 ≤ (K24_rem.filter fun e => q₂ ∈ e).card := card_pos.mpr ⟨{q₂, ws}, mem_filter.mpr ⟨hesK, mem_insert_self _ _⟩⟩
            rw [if_pos h12_in] at hdeg_q2_le; omega
          have hsub : (Finset.univ \ Forb7 q₂).erase cs ⊆ Forb7 q₁ ∩ Forb7 ws := fun x hx => by
            have hxne : x ≠ cs := (mem_erase.mp hx).1
            have hxn2 : x ∉ Forb7 q₂ := (mem_sdiff.mp (mem_of_mem_erase hx)).2
            refine mem_inter.mpr ⟨?_, ?_⟩
            · by_contra hxn1
              have hxL : x ∈ L12 := by change x ∈ k42List7 Forb7 {q₁, q₂}; rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxn1⟩, hxn2⟩
              rw [hL12_eq, mem_singleton] at hxL; exact hxne hxL
            · by_contra hxnW
              have hxL : x ∈ k42List7 Forb7 {q₂, ws} := by rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxn2⟩, hxnW⟩
              rw [hLes, mem_singleton] at hxL; exact hxne hxL
          have hge3 : 3 ≤ ((Finset.univ \ Forb7 q₂).erase cs).card := by
            rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hcs_pair).2⟩),
              card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          have hle2 := (card_le_card hsub).trans (hinter_qw2 q₁ (mem_insert_self _ _) ws hwsW)
          omega
      obtain ⟨ca, hca, cb, hcb, hcab⟩ := one_lt_card.mp (by omega : 1 < bad_sing.card)
      obtain ⟨hcaL12, ea, heaK, hLea⟩ := mem_filter.mp hca
      obtain ⟨hcbL12, eb, hebK, hLeb⟩ := mem_filter.mp hcb
      have hex_pair : ∃ (w1 w2 : Fin 13) (c1' c2' : Fin 7), w1 ∈ W ∧ w2 ∈ W ∧ c1' ≠ c2' ∧
          c1' ∈ L12 ∧ c2' ∈ L12 ∧ ({q₁, w1} : Block13) ∈ K24_rem ∧ ({q₂, w2} : Block13) ∈ K24_rem ∧
          k42List7 Forb7 {q₁, w1} = {c1'} ∧ k42List7 Forb7 {q₂, w2} = {c2'} := by
        obtain ⟨wa, hwaW, rfl | rfl⟩ := hK24_shape ea heaK <;> obtain ⟨wb, hwbW, rfl | rfl⟩ := hK24_shape eb hebK
        · exfalso
          have hne : wa ≠ wb := fun h => hcab (mem_singleton.mp ((hLeb ▸ h ▸ hLea.symm) ▸ mem_singleton_self ca))
          have hFq1 : (Forb7 q₁).card ≤ 3 := by
            have hpos : 1 ≤ (K24_rem.filter fun e => q₁ ∈ e).card := card_pos.mpr ⟨{q₁, wa}, mem_filter.mpr ⟨heaK, mem_insert_self _ _⟩⟩
            rw [if_pos h12_in] at hdeg_q1_le; omega
          exact k42_at_most_one_B01 W Forb7 hinterW q₁ hFq1 wa hwaW wb hwbW hne (by rw [hLea, card_singleton]) (by rw [hLeb, card_singleton])
        · exact ⟨wa, wb, ca, cb, hwaW, hwbW, hcab, hcaL12, hcbL12, heaK, hebK, hLea, hLeb⟩
        · exact ⟨wb, wa, cb, ca, hwbW, hwaW, hcab.symm, hcbL12, hcaL12, hebK, heaK, hLeb, hLea⟩
        · exfalso
          have hne : wa ≠ wb := fun h => hcab (mem_singleton.mp ((hLeb ▸ h ▸ hLea.symm) ▸ mem_singleton_self ca))
          have hFq2 : (Forb7 q₂).card ≤ 3 := by
            have hpos : 1 ≤ (K24_rem.filter fun e => q₂ ∈ e).card := card_pos.mpr ⟨{q₂, wa}, mem_filter.mpr ⟨heaK, mem_insert_self _ _⟩⟩
            rw [if_pos h12_in] at hdeg_q2_le; omega
          exact k42_at_most_one_B01 W Forb7 hinterW q₂ hFq2 wa hwaW wb hwbW hne (by rw [hLea, card_singleton]) (by rw [hLeb, card_singleton])
      obtain ⟨w1, w2, c1', c2', hw1W, hw2W, hc12', hc1'L, hc2'L, h1K, h2K, hL1', hL2'⟩ := hex_pair
      have hFq1_le3 : (Forb7 q₁).card ≤ 3 := by
        have hpos : 1 ≤ (K24_rem.filter fun e => q₁ ∈ e).card := card_pos.mpr ⟨{q₁, w1}, mem_filter.mpr ⟨h1K, mem_insert_self _ _⟩⟩
        rw [if_pos h12_in] at hdeg_q1_le; omega
      have hFq2_le3 : (Forb7 q₂).card ≤ 3 := by
        have hpos : 1 ≤ (K24_rem.filter fun e => q₂ ∈ e).card := card_pos.mpr ⟨{q₂, w2}, mem_filter.mpr ⟨h2K, mem_insert_self _ _⟩⟩
        rw [if_pos h12_in] at hdeg_q2_le; omega
      have hbs_sub2 : bad_sing ⊆ {c1', c2'} := fun c hc => by
        obtain ⟨_, e, heK, hLe⟩ := mem_filter.mp hc
        obtain ⟨w', hw'W, rfl | rfl⟩ := hK24_shape e heK
        · by_cases hw : w' = w1
          · subst hw; exact mem_insert.mpr (Or.inl (mem_singleton.mp ((hL1' ▸ hLe.symm) ▸ mem_singleton_self c)))
          · exact absurd (k42_at_most_one_B01 W Forb7 hinterW q₁ hFq1_le3 w' hw'W w1 hw1W hw (by rw [hLe, card_singleton]) (by rw [hL1', card_singleton])) id
        · by_cases hw : w' = w2
          · subst hw; exact mem_insert.mpr (Or.inr (mem_singleton.mpr (mem_singleton.mp ((hL2' ▸ hLe.symm) ▸ mem_singleton_self c))))
          · exact absurd (k42_at_most_one_B01 W Forb7 hinterW q₂ hFq2_le3 w' hw'W w2 hw2W hw (by rw [hLe, card_singleton]) (by rw [hL2', card_singleton])) id
      have hL12_eq2 : L12 = {c1', c2'} :=
        eq_of_subset_of_card_le (hcov_L12.trans hbs_sub2) (by rw [card_pair hc12']; exact hL12_ge2)
      have hw12_ne : w1 ≠ w2 := fun h => by
        subst h
        have hdw1_ge2 : 2 ≤ (EQQ.filter fun e => w1 ∈ e).card := by
          have hne : ({q₁, w1} : Block13) ≠ {q₂, w1} := fun h => by
            have : q₁ ∈ ({q₂, w1} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : q₁ = q₂ ∨ q₁ = w1) with h' | h'; exact hq12 h'; exact hq1W (h' ▸ hw1W)
          have hsub : ({({q₁, w1} : Block13), {q₂, w1}} : Finset Block13) ⊆ EQQ.filter fun e => w1 ∈ e :=
            insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1K)).1).1, mem_insert_of_mem (mem_singleton_self _)⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2K)).1).1, mem_insert_of_mem (mem_singleton_self _)⟩))
          have := card_le_card hsub; rwa [card_pair hne] at this
        have hFw1_le3 : (Forb7 w1).card ≤ 3 := by have := hdW w1 hw1W; omega
        have hsub : (Finset.univ \ Forb7 w1) \ {c1', c2'} ⊆ Forb7 q₁ ∩ Forb7 q₂ := fun x hx => by
          have hxnW := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
          have hxne1 : x ≠ c1' := fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self _ _)
          have hxne2 : x ≠ c2' := fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
          refine mem_inter.mpr ⟨?_, ?_⟩
          · by_contra hxn1
            have : x ∈ k42List7 Forb7 {q₁, w1} := by rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxn1⟩, hxnW⟩
            rw [hL1', mem_singleton] at this; exact hxne1 this
          · by_contra hxn2
            have : x ∈ k42List7 Forb7 {q₂, w1} := by rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxn2⟩, hxnW⟩
            rw [hL2', mem_singleton] at this; exact hxne2 this
        have hge2 : 2 ≤ ((Finset.univ \ Forb7 w1) \ {c1', c2'}).card := by
          have h1 := card_sdiff_add_card_inter (Finset.univ \ Forb7 w1) {c1', c2'}
          have h2 : ((Finset.univ \ Forb7 w1) ∩ {c1', c2'}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hc12'])
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1; omega
        have hint_ge2 : 2 ≤ (Forb7 q₁ ∩ Forb7 q₂).card := hge2.trans (card_le_card hsub)
        have hu := card_union_add_card_inter (Forb7 q₁) (Forb7 q₂)
        have hL12_eq_u : L12.card = 7 - (Forb7 q₁ ∪ Forb7 q₂).card := by
          have heq : L12 = Finset.univ \ (Forb7 q₁ ∪ Forb7 q₂) := by
            ext x; simp only [L12, k42List7_pair, mem_sdiff, mem_univ, true_and, mem_union]; tauto
          rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        rw [hL12_eq2, card_pair hc12'] at hL12_eq_u; omega
      obtain ⟨m1, hm1M, hq1m1⟩ := mem_biUnion.mp hq1VM
      obtain ⟨m2, hm2M, hq2m2⟩ := mem_biUnion.mp hq2VM
      dsimp only [id] at hq1m1 hq2m2
      have hm12_ne : m1 ≠ m2 := fun h => h12nM (by
        have heq : m1 = {q₁, q₂} := (eq_of_subset_of_card_le (insert_subset hq1m1 (singleton_subset_iff.mpr (h ▸ hq2m2)))
          (by rw [card_pair hq12, hEQQ2 m1 (hMsub hm1M)])).symm
        exact heq ▸ hm1M)
      have hex_wa : ∃ wa ∈ W, m1 = {q₁, wa} := by
        rcases hEq_shape m1 (mem_filter.mpr ⟨hMsub hm1M, fun hW => hq1W (hW hq1m1)⟩) with h12 | ⟨w, hwW, h1 | h2⟩
        · exact absurd (h12 ▸ hm1M) h12nM
        · exact ⟨w, hwW, h1⟩
        · exfalso; have : q₁ ∈ ({q₂, w} : Block13) := h2 ▸ hq1m1
          rcases (by simpa using this : q₁ = q₂ ∨ q₁ = w) with h | h; exact hq12 h; exact hq1W (h ▸ hwW)
      have hex_wb : ∃ wb ∈ W, m2 = {q₂, wb} := by
        rcases hEq_shape m2 (mem_filter.mpr ⟨hMsub hm2M, fun hW => hq2W (hW hq2m2)⟩) with h12 | ⟨w, hwW, h1 | h2⟩
        · exact absurd (h12 ▸ hm2M) h12nM
        · exfalso; have : q₂ ∈ ({q₁, w} : Block13) := h1 ▸ hq2m2
          rcases (by simpa using this : q₂ = q₁ ∨ q₂ = w) with h | h; exact hq12 h.symm; exact hq2W (h ▸ hwW)
        · exact ⟨w, hwW, h2⟩
      obtain ⟨wa, hwaW, hm1_eq⟩ := hex_wa; obtain ⟨wb, hwbW, hm2_eq⟩ := hex_wb
      have hwa_ne1 : wa ≠ w1 := fun h => (mem_sdiff.mp (mem_of_mem_erase h1K)).2 (h ▸ hm1_eq ▸ hm1M)
      have hwb_ne2 : wb ≠ w2 := fun h => (mem_sdiff.mp (mem_of_mem_erase h2K)).2 (h ▸ hm2_eq ▸ hm2M)
      have hm1_nB01 : m1 ∉ B7 ∧ m1 ∉ B1 := by
        refine ⟨fun h7 => k42_at_most_one_B01 W Forb7 hinterW q₁ hFq1_le3 wa hwaW w1 hw1W hwa_ne1 (by rw [← hm1_eq, (mem_filter.mp h7).2]; omega) (by rw [hL1', card_singleton]),
          fun h1 => k42_at_most_one_B01 W Forb7 hinterW q₁ hFq1_le3 wa hwaW w1 hw1W hwa_ne1 (by rw [← hm1_eq, (mem_filter.mp h1).2]) (by rw [hL1', card_singleton])⟩
      have hm2_nB01 : m2 ∉ B7 ∧ m2 ∉ B1 := by
        refine ⟨fun h7 => k42_at_most_one_B01 W Forb7 hinterW q₂ hFq2_le3 wb hwbW w2 hw2W hwb_ne2 (by rw [← hm2_eq, (mem_filter.mp h7).2]; omega) (by rw [hL2', card_singleton]),
          fun h1 => k42_at_most_one_B01 W Forb7 hinterW q₂ hFq2_le3 wb hwbW w2 hw2W hwb_ne2 (by rw [← hm2_eq, (mem_filter.mp h1).2]) (by rw [hL2', card_singleton])⟩
      have hMB7_0 : (M ∩ B7).card = 0 := by
        rw [card_eq_zero]; ext e; simp only [mem_inter, notMem_empty, iff_false]
        rintro ⟨heM, he7⟩
        obtain ⟨z, hz⟩ := hB7_hits_q e (hMsub heM) (mem_filter.mp he7).2
        rcases (by simpa using (mem_inter.mp hz).2 : z = q₁ ∨ z = q₂) with rfl | rfl
        · have heq : e = m1 := by
            by_contra hne; exact disjoint_left.mp (hMmatch e heM m1 hm1M hne) (mem_inter.mp hz).1 hq1m1
          exact hm1_nB01.1 (heq ▸ he7)
        · have heq : e = m2 := by
            by_contra hne; exact disjoint_left.mp (hMmatch e heM m2 hm2M hne) (mem_inter.mp hz).1 hq2m2
          exact hm2_nB01.1 (heq ▸ he7)
      have hM_ge2 : 2 ≤ M.card := by
        have := card_le_card (insert_subset hm1M (singleton_subset_iff.mpr hm2M)); rwa [card_pair hm12_ne] at this
      by_cases hM2 : M.card = 2
      · have hMeq : M = {m1, m2} := (eq_of_subset_of_card_le (insert_subset hm1M (singleton_subset_iff.mpr hm2M))
          (by rw [card_pair hm12_ne, hM2])).symm
        have hMB1_0 : (M ∩ B1).card = 0 := by
          rw [card_eq_zero]; ext e; simp only [hMeq, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨rfl | rfl, h1⟩; exact hm1_nB01.2 h1; exact hm2_nB01.2 h1
        let M' : Finset Block13 := {{q₁, w1}, {q₂, w2}}
        have hdj12 : Disjoint ({q₁, w1} : Block13) {q₂, w2} := disjoint_left.mpr fun z h1 h2 => by
          rcases (by simpa using h1 : z = q₁ ∨ z = w1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = q₂ ∨ _ = w2) with h | h
          · exact hq12 h
          · exact hq1W (h ▸ hw2W)
          · exact hq2W (h ▸ hw1W)
          · exact hw12_ne h
        have hne12 : ({q₁, w1} : Block13) ≠ {q₂, w2} := fun h => disjoint_left.mp hdj12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
        have h1E : ({q₁, w1} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1K)).1).1
        have h2E : ({q₂, w2} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2K)).1).1
        have hsc := hM_max M' (insert_subset h1E (singleton_subset_iff.mpr h2E))
          (fun e₁ h1 e₂ h2 hne => by
            rcases (by simpa [M'] using h1 : e₁ = {q₁, w1} ∨ e₁ = {q₂, w2}) with rfl | rfl <;>
              rcases (by simpa [M'] using h2 : e₂ = {q₁, w1} ∨ e₂ = {q₂, w2}) with rfl | rfl
            · exact absurd rfl hne
            · exact hdj12
            · exact hdj12.symm
            · exact absurd rfl hne)
        have hM'2 : M'.card = 2 := card_pair hne12
        have hM'B1 : (M' ∩ B1).card = 2 := by
          have heq : M' ∩ B1 = M' := inter_eq_left.mpr (insert_subset (mem_filter.mpr ⟨h1E, by rw [hL1', card_singleton]⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2E, by rw [hL2', card_singleton]⟩)))
          rw [heq, hM'2]
        have hVMq_le2 : (VM ∩ {q₁, q₂}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
        unfold k42Score at hsc; dsimp only [VM, B7, B1] at hMB7_0 hMB1_0 hM'B1 hVMq_le2; omega
      · have hM3' : M.card = 3 := by omega
        have hVMeq : VM = Q := eq_of_subset_of_card_le hVM_sub_Q (by omega)
        have hw1Q : w1 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw1W)
        have hw2Q : w2 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw2W)
        obtain ⟨mw1, hmw1M, hw1_mw1⟩ := mem_biUnion.mp (hVMeq.symm ▸ hw1Q)
        obtain ⟨mw2, hmw2M, hw2_mw2⟩ := mem_biUnion.mp (hVMeq.symm ▸ hw2Q)
        have h1E : ({q₁, w1} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1K)).1).1
        have h2E : ({q₂, w2} : Block13) ∈ EQQ := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2K)).1).1
        have hdw1_ge2 : 2 ≤ (EQQ.filter fun e => w1 ∈ e).card := by
          have hne : ({q₁, w1} : Block13) ≠ mw1 := fun h => (mem_sdiff.mp (mem_of_mem_erase h1K)).2 (h ▸ hmw1M)
          have hsub : ({({q₁, w1} : Block13), mw1} : Finset Block13) ⊆ EQQ.filter fun e => w1 ∈ e :=
            insert_subset (mem_filter.mpr ⟨h1E, mem_insert_of_mem (mem_singleton_self _)⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hMsub hmw1M, hw1_mw1⟩))
          have := card_le_card hsub; rwa [card_pair hne] at this
        have hdw2_ge2 : 2 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
          have hne : ({q₂, w2} : Block13) ≠ mw2 := fun h => (mem_sdiff.mp (mem_of_mem_erase h2K)).2 (h ▸ hmw2M)
          have hsub : ({({q₂, w2} : Block13), mw2} : Finset Block13) ⊆ EQQ.filter fun e => w2 ∈ e :=
            insert_subset (mem_filter.mpr ⟨h2E, mem_insert_of_mem (mem_singleton_self _)⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hMsub hmw2M, hw2_mw2⟩))
          have := card_le_card hsub; rwa [card_pair hne] at this
        have hFw1_le3 : (Forb7 w1).card ≤ 3 := by have := hdW w1 hw1W; omega
        have hFw2_le3 : (Forb7 w2).card ≤ 3 := by have := hdW w2 hw2W; omega
        have hU1_6 : (Forb7 q₁ ∪ Forb7 w1).card = 6 := by
          have h1 : (Finset.univ \ (Forb7 q₁ ∪ Forb7 w1)).card = 1 := by
            have := congrArg Finset.card hL1'; rw [card_singleton] at this
            convert this using 2; ext x; simp only [k42List7_pair, mem_sdiff, mem_univ, true_and, mem_union]; tauto
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1; omega
        have hU2_6 : (Forb7 q₂ ∪ Forb7 w2).card = 6 := by
          have h1 : (Finset.univ \ (Forb7 q₂ ∪ Forb7 w2)).card = 1 := by
            have := congrArg Finset.card hL2'; rw [card_singleton] at this
            convert this using 2; ext x; simp only [k42List7_pair, mem_sdiff, mem_univ, true_and, mem_union]; tauto
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1; omega
        have hcu1 := card_union_add_card_inter (Forb7 q₁) (Forb7 w1)
        have hcu2 := card_union_add_card_inter (Forb7 q₂) (Forb7 w2)
        have hFq1_eq3 : (Forb7 q₁).card = 3 := by omega
        have hFw1_eq3 : (Forb7 w1).card = 3 := by omega
        have hFw2_eq3 : (Forb7 w2).card = 3 := by omega
        have hdj_w12 : Disjoint (Forb7 w1) (Forb7 w2) := disjoint_left.mpr fun c hc1 hc2 => by
          have hcn_q1 : c ∉ Forb7 q₁ := by
            have h0 : (Forb7 q₁ ∩ Forb7 w1).card = 0 := by omega
            rw [card_eq_zero] at h0; exact fun h => notMem_empty c (h0 ▸ mem_inter.mpr ⟨h, hc1⟩)
          have hcn_q2 : c ∉ Forb7 q₂ := by
            have h0 : (Forb7 q₂ ∩ Forb7 w2).card = 0 := by omega
            rw [card_eq_zero] at h0; exact fun h => notMem_empty c (h0 ▸ mem_inter.mpr ⟨h, hc2⟩)
          have hcL12 : c ∈ L12 := by change c ∈ k42List7 Forb7 {q₁, q₂}; rw [k42List7_pair]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcn_q1⟩, hcn_q2⟩
          rw [hL12_eq2] at hcL12
          rcases (by simpa using hcL12 : c = c1' ∨ c = c2') with hc | hc
          · have : c ∈ k42List7 Forb7 {q₁, w1} := by rw [hc, hL1']; exact mem_singleton_self _
            exact (mem_sdiff.mp (k42List7_pair Forb7 q₁ w1 ▸ this)).2 hc1
          · have : c ∈ k42List7 Forb7 {q₂, w2} := by rw [hc, hL2']; exact mem_singleton_self _
            exact (mem_sdiff.mp (k42List7_pair Forb7 q₂ w2 ▸ this)).2 hc2
        have hdj_Ew12 : Disjoint (Ext.filter fun D => w1 ∈ D) (Ext.filter fun D => w2 ∈ D) :=
          disjoint_left.mpr fun D h1 h2 => disjoint_left.mp hdj_w12
            (by rw [hForbW_eq w1 hw1W]; exact mem_image_of_mem cExt h1)
            (by rw [hForbW_eq w2 hw2W]; exact mem_image_of_mem cExt h2)
        have hun_Ew12 : (Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D) = Ext :=
          eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
            (by rw [card_union_of_disjoint hdj_Ew12, ← hForbW_card w1 hw1W, ← hForbW_card w2 hw2W, hFw1_eq3, hFw2_eq3]; exact hExt_le6)
        have hEq1_sub : Ext.filter (fun D => q₁ ∈ D) ⊆ Ext.filter fun D => w2 ∈ D := fun D hD => by
          rcases mem_union.mp (hun_Ew12.symm ▸ (mem_filter.mp hD).1) with h1 | h2
          · exfalso; exact hExt_disj_EQQ {q₁, w1} h1E D (mem_filter.mp hD).1
              (insert_subset (mem_filter.mp hD).2 (singleton_subset_iff.mpr (mem_filter.mp h1).2))
          · exact h2
        have hEq1_2 : (Ext.filter fun D => q₁ ∈ D).card = 2 := by omega
        obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < (Ext.filter fun D => q₁ ∈ D).card)
        have hq1_ne_w2 : q₁ ≠ w2 := fun h => hq1W (h ▸ hw2W)
        have hsub : ({q₁, w2} : Block13) ⊆ A ∩ B :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (hEq1_sub hA)).2, (mem_filter.mp (hEq1_sub hB)).2⟩))
        have hle1 := (card_le_card hsub).trans (hExt_lin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB)
        rw [card_pair hq1_ne_w2] at hle1; omega
  obtain ⟨c0, hc0⟩ := hex_c0
  have hc0L12 : c0 ∈ L12 := (mem_sdiff.mp hc0).1
  have hc0_ns : c0 ∉ bad_sing := fun h => (mem_sdiff.mp hc0).2 (mem_union_left _ h)
  have hc0_np : c0 ∉ bad_pair := fun h => (mem_sdiff.mp hc0).2 (mem_union_right _ h)
  have hc0_pair : c0 ∈ (Finset.univ \ Forb7 q₁) \ Forb7 q₂ := k42List7_pair Forb7 q₁ q₂ ▸ hc0L12
  have hc0n1 : c0 ∉ Forb7 q₁ := (mem_sdiff.mp (mem_sdiff.mp hc0_pair).1).2
  have hc0n2 : c0 ∉ Forb7 q₂ := (mem_sdiff.mp hc0_pair).2
  let Av1 := (Finset.univ \ Forb7 q₁).erase c0
  let Av2 := (Finset.univ \ Forb7 q₂).erase c0
  have hAv1 : (K24_rem.filter fun e => q₁ ∈ e).card + 2 ≤ Av1.card := by
    rw [if_pos h12_in] at hdeg_q1_le
    dsimp only [Av1]; rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hc0n1⟩), card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hAv2 : (K24_rem.filter fun e => q₂ ∈ e).card + 2 ≤ Av2.card := by
    rw [if_pos h12_in] at hdeg_q2_le
    dsimp only [Av2]; rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hc0n2⟩), card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hL1_1 : ∀ w ∈ W, ({q₁, w} : Block13) ∈ K24_rem → 1 ≤ (Av1 \ Forb7 w).card := fun w _ hK => by
    have heq : Av1 \ Forb7 w = (k42List7 Forb7 {q₁, w}).erase c0 := by
      ext c; simp only [Av1, k42List7_pair, mem_sdiff, mem_erase, mem_univ, true_and]; tauto
    rw [heq]
    have hpos := hList7_pos {q₁, w} (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase hK)).1).1, (mem_sdiff.mp (mem_of_mem_erase hK)).2⟩)
    by_cases hc : c0 ∈ k42List7 Forb7 {q₁, w}
    · rw [card_erase_of_mem hc]
      by_contra hlt; have h1 : (k42List7 Forb7 {q₁, w}).card = 1 := by omega
      have heq1 : k42List7 Forb7 {q₁, w} = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by rw [card_singleton]; omega)).symm
      exact hc0_ns (mem_filter.mpr ⟨hc0L12, {q₁, w}, hK, heq1⟩)
    · rw [erase_eq_of_notMem hc]; exact hpos
  have hL1_2 : ∀ w ∈ W, ({q₂, w} : Block13) ∈ K24_rem → 1 ≤ (Av2 \ Forb7 w).card := fun w _ hK => by
    have heq : Av2 \ Forb7 w = (k42List7 Forb7 {q₂, w}).erase c0 := by
      ext c; simp only [Av2, k42List7_pair, mem_sdiff, mem_erase, mem_univ, true_and]; tauto
    rw [heq]
    have hpos := hList7_pos {q₂, w} (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase hK)).1).1, (mem_sdiff.mp (mem_of_mem_erase hK)).2⟩)
    by_cases hc : c0 ∈ k42List7 Forb7 {q₂, w}
    · rw [card_erase_of_mem hc]
      by_contra hlt; have h1 : (k42List7 Forb7 {q₂, w}).card = 1 := by omega
      have heq1 : k42List7 Forb7 {q₂, w} = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by rw [card_singleton]; omega)).symm
      exact hc0_ns (mem_filter.mpr ⟨hc0L12, {q₂, w}, hK, heq1⟩)
    · rw [erase_eq_of_notMem hc]; exact hpos
  have hL2 : ∀ w ∈ W, ({q₁, w} : Block13) ∈ K24_rem → ({q₂, w} : Block13) ∈ K24_rem →
      2 ≤ ((Av1 \ Forb7 w) ∪ (Av2 \ Forb7 w)).card := fun w hwW h1K h2K => by
    have heq : (Av1 \ Forb7 w) ∪ (Av2 \ Forb7 w) = (k42List7 Forb7 {q₁, w} ∪ k42List7 Forb7 {q₂, w}).erase c0 := by
      ext c; simp only [Av1, Av2, k42List7_pair, mem_union, mem_sdiff, mem_erase, mem_univ, true_and]
      constructor
      · rintro (⟨⟨hne, h1⟩, hw⟩ | ⟨⟨hne, h2⟩, hw⟩)
        · exact ⟨hne, Or.inl ⟨h1, hw⟩⟩
        · exact ⟨hne, Or.inr ⟨h2, hw⟩⟩
      · rintro ⟨hne, ⟨h1, hw⟩ | ⟨h2, hw⟩⟩
        · exact Or.inl ⟨⟨hne, h1⟩, hw⟩
        · exact Or.inr ⟨⟨hne, h2⟩, hw⟩
    rw [heq]
    have hdw_ge2 : 2 ≤ (EQQ.filter fun e => w ∈ e).card := by
      have hne : ({q₁, w} : Block13) ≠ {q₂, w} := fun h => by
        have : q₁ ∈ ({q₂, w} : Block13) := h ▸ mem_insert_self _ _
        rcases (by simpa using this : q₁ = q₂ ∨ q₁ = w) with h' | h'; exact hq12 h'; exact hq1W (h' ▸ hwW)
      have hsub : ({({q₁, w} : Block13), {q₂, w}} : Finset Block13) ⊆ EQQ.filter fun e => w ∈ e :=
        insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1K)).1).1, mem_insert_of_mem (mem_singleton_self _)⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2K)).1).1, mem_insert_of_mem (mem_singleton_self _)⟩))
      have := card_le_card hsub; rwa [card_pair hne] at this
    have hU_ge2 : 2 ≤ (k42List7 Forb7 {q₁, w} ∪ k42List7 Forb7 {q₂, w}).card := by
      have hU_eq : k42List7 Forb7 {q₁, w} ∪ k42List7 Forb7 {q₂, w} = Finset.univ \ ((Forb7 q₁ ∩ Forb7 q₂) ∪ Forb7 w) := by
        ext c; simp only [k42List7_pair, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]; tauto
      rw [hU_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h1 := (card_le_card (hinter_q12_edge h12EQQ)).trans (by rw [card_pair hc12])
      have h2 : (Forb7 w).card ≤ 3 := by have := hdW w hwW; omega
      have h3 := card_union_le (Forb7 q₁ ∩ Forb7 q₂) (Forb7 w); omega
    by_cases hc : c0 ∈ k42List7 Forb7 {q₁, w} ∪ k42List7 Forb7 {q₂, w}
    · rw [card_erase_of_mem hc]
      by_contra hlt; exact hc0_np (mem_filter.mpr ⟨hc0L12, w, hwW, h1K, h2K, by omega, hc⟩)
    · rw [erase_eq_of_notMem hc]; exact hU_ge2
  obtain ⟨colK, hK1, hK2, hKp⟩ := color_K24_hall_pass q₁ q₂ hq12 W hq1W hq2W K24_rem hK24_shape
    Av1 Av2 Forb7 hAv1 hAv2 hinterW hL1_1 hL1_2 hL2
  refine ⟨fun e => if e = {q₁, q₂} then c0 else colK e, fun e he x hxe => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
  · dsimp only; by_cases he12 : e = {q₁, q₂}
    · rw [if_pos he12]; rw [he12] at hxe
      rcases (by simpa using hxe : x = q₁ ∨ x = q₂) with rfl | rfl <;> assumption
    · rw [if_neg he12]
      have heK : e ∈ K24_rem := mem_erase.mpr ⟨he12, he⟩
      obtain ⟨w, hwW, rfl | rfl⟩ := hK24_shape e heK
      · have hc := hK1 w hwW heK
        rcases (by simpa using hxe : x = q₁ ∨ x = w) with rfl | rfl
        · exact (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp hc).1)).2
        · exact (mem_sdiff.mp hc).2
      · have hc := hK2 w hwW heK
        rcases (by simpa using hxe : x = q₂ ∨ x = w) with rfl | rfl
        · exact (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp hc).1)).2
        · exact (mem_sdiff.mp hc).2
  · dsimp only
    have hcolK_ne_c0 : ∀ e ∈ K24_rem, colK e ≠ c0 := fun e heK => by
      obtain ⟨w, hwW, rfl | rfl⟩ := hK24_shape e heK
      · exact (mem_erase.mp (mem_sdiff.mp (hK1 w hwW heK)).1).1
      · exact (mem_erase.mp (mem_sdiff.mp (hK2 w hwW heK)).1).1
    by_cases h112 : e₁ = {q₁, q₂}
    · have h212 : e₂ ≠ {q₁, q₂} := h112 ▸ hne.symm
      rw [if_pos h112, if_neg h212]; exact (hcolK_ne_c0 e₂ (mem_erase.mpr ⟨h212, h2⟩)).symm
    · by_cases h212 : e₂ = {q₁, q₂}
      · rw [if_neg h112, if_pos h212]; exact hcolK_ne_c0 e₁ (mem_erase.mpr ⟨h112, h1⟩)
      · rw [if_neg h112, if_neg h212]; exact hKp e₁ (mem_erase.mpr ⟨h112, h1⟩) e₂ (mem_erase.mpr ⟨h212, h2⟩) hne hint

set_option maxHeartbeats 3200000 in
/-- Half 1 of `k_4 = 2` Case 2: `Eq \ M` admits a proper `Fin 7`-coloring avoiding `Forb7`. -/
lemma eqq_color_k4_2_case2_half1
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hW4 : W.card = 4)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (c1 c2 : Fin 7) (hc12 : c1 ≠ c2)
    (cExt : Block13 → Fin 7)
    (hcExt_inj : Set.InjOn cExt (Ext : Set Block13))
    (hcExt_ne1 : ∀ D ∈ Ext, q₁ ∈ D → cExt D ≠ c1)
    (hcExt_ne2 : ∀ D ∈ Ext, q₂ ∈ D → cExt D ≠ c2)
    (hForbW_eq : ∀ w ∈ W, Forb7 w = (Ext.filter fun D => w ∈ D).image cExt)
    (hForbq1_eq : Forb7 q₁ = insert c1 ((Ext.filter fun D => q₁ ∈ D).image cExt))
    (hForbq2_eq : Forb7 q₂ = insert c2 ((Ext.filter fun D => q₂ ∈ D).image cExt))
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (hdq1 : (EQQ.filter fun e => q₁ ∈ e).card + (Forb7 q₁).card ≤ 6)
    (hdq2 : (EQQ.filter fun e => q₂ ∈ e).card + (Forb7 q₂).card ≤ 6)
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1)
    (hinter_qw2 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, (Forb7 q ∩ Forb7 w).card ≤ 2)
    (hinter_q12_edge : ({q₁, q₂} : Block13) ∈ EQQ → Forb7 q₁ ∩ Forb7 q₂ ⊆ {c1, c2})
    (hinter_q12_any : (Forb7 q₁ ∩ Forb7 q₂).card ≤ 3)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hList7_pos : ∀ e ∈ EQQ \ M, 1 ≤ (k42List7 Forb7 e).card)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M) :
    let Eq_rem := (EQQ.filter fun e => ¬ e ⊆ W) \ M
    ∃ col : Block13 → Fin 7,
      (∀ e ∈ Eq_rem, ∀ x ∈ e, col e ∉ Forb7 x) ∧
      (∀ e₁ ∈ Eq_rem, ∀ e₂ ∈ Eq_rem, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  intro Eq_rem
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  have hQ6 : Q.card = 6 := by
    rw [hQ_eq, card_insert_of_notMem (by simp [hq12, hq1W]), card_insert_of_notMem hq2W, hW4]
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hM3 := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).2
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card := fun w hw => by
    rw [hForbW_eq w hw, card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]
  have hdW : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card + (Forb7 w).card ≤ 5 := fun w hw => by
    have := hdW_tight w hw; rw [hForbW_card w hw]; omega
  have hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card := by
    rw [hForbq1_eq, card_insert_of_notMem (fun h => by
      obtain ⟨D, hD, hDc⟩ := mem_image.mp h
      exact hcExt_ne1 D (mem_filter.mp hD).1 (mem_filter.mp hD).2 hDc),
      card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]; omega
  have hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card := by
    rw [hForbq2_eq, card_insert_of_notMem (fun h => by
      obtain ⟨D, hD, hDc⟩ := mem_image.mp h
      exact hcExt_ne2 D (mem_filter.mp hD).1 (mem_filter.mp hD).2 hDc),
      card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]; omega
  have hEq_shape : ∀ e ∈ EQQ.filter fun e => ¬ e ⊆ W, e = {q₁, q₂} ∨ ∃ w ∈ W, e = {q₁, w} ∨ e = {q₂, w} := fun e he => by
    have heEQQ := (mem_filter.mp he).1; have hnotW := (mem_filter.mp he).2
    obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (hEQQ2 e heEQQ)
    have haQ := hEQQsub e heEQQ (heab ▸ mem_insert_self _ _)
    have hbQ := hEQQsub e heEQQ (heab ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [hQ_eq] at haQ hbQ
    rcases mem_insert.mp haQ with rfl | ha' <;> rcases mem_insert.mp hbQ with rfl | hb'
    · exact absurd rfl hab
    · rcases mem_insert.mp hb' with rfl | hbW; exact Or.inl heab; exact Or.inr ⟨b, hbW, Or.inl heab⟩
    · rcases mem_insert.mp ha' with rfl | haW; exact Or.inl (heab.trans (pair_comm _ _)); exact Or.inr ⟨a, haW, Or.inl (heab.trans (pair_comm _ _))⟩
    · rcases mem_insert.mp ha' with rfl | haW <;> rcases mem_insert.mp hb' with rfl | hbW
      · exact absurd rfl hab
      · exact Or.inr ⟨b, hbW, Or.inr heab⟩
      · exact Or.inr ⟨a, haW, Or.inr (heab.trans (pair_comm _ _))⟩
      · exfalso; apply hnotW; intro x hx; rw [heab] at hx
        rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl <;> assumption
  by_cases hq1VM : q₁ ∈ VM
  · by_cases hq2VM : q₂ ∈ VM
    · -- CASE A: q₁ ∈ VM AND q₂ ∈ VM!
      let K24_rem : Finset Block13 := Eq_rem.erase {q₁, q₂}
      have hK24_shape : ∀ e ∈ K24_rem, ∃ w ∈ W, e = {q₁, w} ∨ e = {q₂, w} := fun e he => by
        rcases hEq_shape e (mem_sdiff.mp (mem_of_mem_erase he)).1 with h12 | hw
        · exact absurd h12 (mem_erase.mp he).1
        · exact hw
      have hdeg_q1_le : (K24_rem.filter fun e => q₁ ∈ e).card + 1 +
          (if ({q₁, q₂} : Block13) ∈ Eq_rem then 1 else 0) ≤ (EQQ.filter fun e => q₁ ∈ e).card := by
        obtain ⟨m1, hm1M, hq1m1⟩ := mem_biUnion.mp hq1VM
        by_cases h12 : ({q₁, q₂} : Block13) ∈ Eq_rem
        · rw [if_pos h12]
          have hsub : insert m1 (insert {q₁, q₂} (K24_rem.filter fun e => q₁ ∈ e)) ⊆ EQQ.filter fun e => q₁ ∈ e :=
            insert_subset (mem_filter.mpr ⟨hMsub hm1M, hq1m1⟩)
              (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h12).1).1, mem_insert_self _ _⟩)
                (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩))
          have h12nK : ({q₁, q₂} : Block13) ∉ K24_rem.filter fun e => q₁ ∈ e := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have hm1n : m1 ∉ insert ({q₁, q₂} : Block13) (K24_rem.filter fun e => q₁ ∈ e) := fun h => by
            rcases mem_insert.mp h with rfl | h'; exact (mem_sdiff.mp h12).2 hm1M
            exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h').1)).2 hm1M
          have hc := card_le_card hsub; rw [card_insert_of_notMem hm1n, card_insert_of_notMem h12nK] at hc; omega
        · rw [if_neg h12, add_zero]
          have hsub : insert m1 (K24_rem.filter fun e => q₁ ∈ e) ⊆ EQQ.filter fun e => q₁ ∈ e :=
            insert_subset (mem_filter.mpr ⟨hMsub hm1M, hq1m1⟩)
              (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩)
          have hm1n : m1 ∉ K24_rem.filter fun e => q₁ ∈ e := fun h =>
            (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h).1)).2 hm1M
          have hc := card_le_card hsub; rw [card_insert_of_notMem hm1n] at hc; omega
      have hdeg_q2_le : (K24_rem.filter fun e => q₂ ∈ e).card + 1 +
          (if ({q₁, q₂} : Block13) ∈ Eq_rem then 1 else 0) ≤ (EQQ.filter fun e => q₂ ∈ e).card := by
        obtain ⟨m2, hm2M, hq2m2⟩ := mem_biUnion.mp hq2VM
        by_cases h12 : ({q₁, q₂} : Block13) ∈ Eq_rem
        · rw [if_pos h12]
          have hsub : insert m2 (insert {q₁, q₂} (K24_rem.filter fun e => q₂ ∈ e)) ⊆ EQQ.filter fun e => q₂ ∈ e :=
            insert_subset (mem_filter.mpr ⟨hMsub hm2M, hq2m2⟩)
              (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h12).1).1, mem_insert_of_mem (mem_singleton_self _)⟩)
                (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩))
          have h12nK : ({q₁, q₂} : Block13) ∉ K24_rem.filter fun e => q₂ ∈ e := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have hm2n : m2 ∉ insert ({q₁, q₂} : Block13) (K24_rem.filter fun e => q₂ ∈ e) := fun h => by
            rcases mem_insert.mp h with rfl | h'; exact (mem_sdiff.mp h12).2 hm2M
            exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h').1)).2 hm2M
          have hc := card_le_card hsub; rw [card_insert_of_notMem hm2n, card_insert_of_notMem h12nK] at hc; omega
        · rw [if_neg h12, add_zero]
          have hsub : insert m2 (K24_rem.filter fun e => q₂ ∈ e) ⊆ EQQ.filter fun e => q₂ ∈ e :=
            insert_subset (mem_filter.mpr ⟨hMsub hm2M, hq2m2⟩)
              (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp he).1)).1).1, (mem_filter.mp he).2⟩)
          have hm2n : m2 ∉ K24_rem.filter fun e => q₂ ∈ e := fun h =>
            (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h).1)).2 hm2M
          have hc := card_le_card hsub; rw [card_insert_of_notMem hm2n] at hc; omega
      by_cases h12_in : ({q₁, q₂} : Block13) ∈ Eq_rem
      · exact k42_half1_both_VM_q12 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext
          hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ Forb7 c1 c2 hc12 cExt
          hcExt_inj hcExt_ne1 hcExt_ne2 hForbW_eq hForbq1_eq hForbq2_eq hdW_tight hdq1 hdq2
          hinterW hinter_qw1 hinter_qw2 hinter_q12_edge hinter_q12_any M hMsub hMmatch
          hList7_pos hB7_hits_q hM_max hq1VM hq2VM h12_in
      · have hK_eq : K24_rem = Eq_rem := erase_eq_of_notMem h12_in
        let Av1 := Finset.univ \ Forb7 q₁
        let Av2 := Finset.univ \ Forb7 q₂
        have hAv1 : (K24_rem.filter fun e => q₁ ∈ e).card + 2 ≤ Av1.card := by
          rw [if_neg h12_in, add_zero] at hdeg_q1_le
          dsimp only [Av1]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hAv2 : (K24_rem.filter fun e => q₂ ∈ e).card + 2 ≤ Av2.card := by
          rw [if_neg h12_in, add_zero] at hdeg_q2_le
          dsimp only [Av2]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hL1_1 : ∀ w ∈ W, ({q₁, w} : Block13) ∈ K24_rem → 1 ≤ (Av1 \ Forb7 w).card := fun w _ hK => by
          rw [← k42List7_pair]
          exact hList7_pos {q₁, w} (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase hK)).1).1, (mem_sdiff.mp (mem_of_mem_erase hK)).2⟩)
        have hL1_2 : ∀ w ∈ W, ({q₂, w} : Block13) ∈ K24_rem → 1 ≤ (Av2 \ Forb7 w).card := fun w _ hK => by
          rw [← k42List7_pair]
          exact hList7_pos {q₂, w} (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase hK)).1).1, (mem_sdiff.mp (mem_of_mem_erase hK)).2⟩)
        have hL2 : ∀ w ∈ W, ({q₁, w} : Block13) ∈ K24_rem → ({q₂, w} : Block13) ∈ K24_rem →
            2 ≤ ((Av1 \ Forb7 w) ∪ (Av2 \ Forb7 w)).card := by
          intro w hwW h1K h2K
          by_contra hlt
          have h1E := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h1K)).1).1
          have h2E := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase h2K)).1).1
          have h1nM := (mem_sdiff.mp (mem_of_mem_erase h1K)).2
          have h2nM := (mem_sdiff.mp (mem_of_mem_erase h2K)).2
          have hU_eq : (Av1 \ Forb7 w) ∪ (Av2 \ Forb7 w) = Finset.univ \ ((Forb7 q₁ ∩ Forb7 q₂) ∪ Forb7 w) := by
            ext c; simp only [Av1, Av2, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]; tauto
          rw [hU_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hlt
          have hdw_ge2 : 2 ≤ (EQQ.filter fun e => w ∈ e).card := by
            have hne : ({q₁, w} : Block13) ≠ {q₂, w} := fun h => by
              have : q₁ ∈ ({q₂, w} : Block13) := h ▸ mem_insert_self _ _
              rcases (by simpa using this : q₁ = q₂ ∨ q₁ = w) with h' | h'; exact hq12 h'; exact hq1W (h' ▸ hwW)
            have hsub : ({({q₁, w} : Block13), {q₂, w}} : Finset Block13) ⊆ EQQ.filter fun e => w ∈ e :=
              insert_subset (mem_filter.mpr ⟨h1E, mem_insert_of_mem (mem_singleton_self _)⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2E, mem_insert_of_mem (mem_singleton_self _)⟩))
            have := card_le_card hsub; rwa [card_pair hne] at this
          by_cases h12M : ({q₁, q₂} : Block13) ∈ M
          · have h1 := (card_le_card (hinter_q12_edge (hMsub h12M))).trans (by rw [card_pair hc12])
            have h2 : (Forb7 w).card ≤ 3 := by have := hdW w hwW; omega
            have h3 := card_union_le (Forb7 q₁ ∩ Forb7 q₂) (Forb7 w); omega
          · have hwnVM : w ∉ VM := fun hwVM => by
              obtain ⟨mw, hmwM, hw_mw⟩ := mem_biUnion.mp hwVM
              have hne1 : ({q₁, w} : Block13) ≠ mw := fun h => h1nM (h ▸ hmwM)
              have hne2 : ({q₂, w} : Block13) ≠ mw := fun h => h2nM (h ▸ hmwM)
              have hne12 : ({q₁, w} : Block13) ≠ {q₂, w} := fun h => by
                have : q₁ ∈ ({q₂, w} : Block13) := h ▸ mem_insert_self _ _
                rcases (by simpa using this : q₁ = q₂ ∨ q₁ = w) with h' | h'; exact hq12 h'; exact hq1W (h' ▸ hwW)
              have hsub : ({({q₁, w} : Block13), {q₂, w}, mw} : Finset Block13) ⊆ EQQ.filter fun e => w ∈ e :=
                insert_subset (mem_filter.mpr ⟨h1E, mem_insert_of_mem (mem_singleton_self _)⟩)
                  (insert_subset (mem_filter.mpr ⟨h2E, mem_insert_of_mem (mem_singleton_self _)⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hMsub hmwM, hw_mw⟩)))
              have h3 : 3 ≤ (EQQ.filter fun e => w ∈ e).card := by
                have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne12, hne1]), card_pair hne2] at this; exact this
              have hFw2 : (Forb7 w).card ≤ 2 := by have := hdW w hwW; omega
              have hu := card_union_le (Forb7 q₁ ∩ Forb7 q₂) (Forb7 w); omega
            have hFw_le3 : (Forb7 w).card ≤ 3 := by have := hdW w hwW; omega
            have hcu := card_union_add_card_inter (Forb7 q₁ ∩ Forb7 q₂) (Forb7 w)
            have hFw_eq3 : (Forb7 w).card = 3 := by omega
            have hFq12_eq3 : (Forb7 q₁ ∩ Forb7 q₂).card = 3 := by omega
            have hdj_q12_w : Disjoint ((Ext.filter fun D => q₁ ∈ D) ∪ (Ext.filter fun D => q₂ ∈ D)) (Ext.filter fun D => w ∈ D) :=
              disjoint_left.mpr fun D h1 h2 => by
                rcases mem_union.mp h1 with hq1 | hq2
                · exact hExt_disj_EQQ {q₁, w} h1E D (mem_filter.mp hq1).1 (insert_subset (mem_filter.mp hq1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
                · exact hExt_disj_EQQ {q₂, w} h2E D (mem_filter.mp hq2).1 (insert_subset (mem_filter.mp hq2).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
            have hEq12_le3 : ((Ext.filter fun D => q₁ ∈ D) ∪ (Ext.filter fun D => q₂ ∈ D)).card ≤ 3 := by
              have h1 := card_le_card (union_subset
                (union_subset (filter_subset (fun D => q₁ ∈ D) Ext) (filter_subset (fun D => q₂ ∈ D) Ext))
                (filter_subset (fun D => w ∈ D) Ext))
              rw [card_union_of_disjoint hdj_q12_w, ← hForbW_card w hwW, hFw_eq3] at h1; omega
            have hFq12_diff_le1 : ((Forb7 q₁ ∩ Forb7 q₂) \ {c1, c2}).card ≤ 1 := by
              rw [Finset.card_le_one]; intro ca ha cb hb
              have ha1 := (mem_inter.mp (mem_sdiff.mp ha).1).1; have ha2 := (mem_inter.mp (mem_sdiff.mp ha).1).2
              have hb1 := (mem_inter.mp (mem_sdiff.mp hb).1).1; have hb2 := (mem_inter.mp (mem_sdiff.mp hb).1).2
              have han1 : ca ≠ c1 := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_self _ _)
              have han2 : ca ≠ c2 := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
              have hbn1 : cb ≠ c1 := fun h => (mem_sdiff.mp hb).2 (h ▸ mem_insert_self _ _)
              have hbn2 : cb ≠ c2 := fun h => (mem_sdiff.mp hb).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
              rw [hForbq1_eq] at ha1 hb1; rw [hForbq2_eq] at ha2 hb2
              obtain ⟨Da1, hDa1, hca1⟩ := mem_image.mp ((mem_insert.mp ha1).resolve_left han1)
              obtain ⟨Da2, hDa2, hca2⟩ := mem_image.mp ((mem_insert.mp ha2).resolve_left han2)
              obtain ⟨Db1, hDb1, hcb1⟩ := mem_image.mp ((mem_insert.mp hb1).resolve_left hbn1)
              obtain ⟨Db2, hDb2, hcb2⟩ := mem_image.mp ((mem_insert.mp hb2).resolve_left hbn2)
              have hDa_eq : Da1 = Da2 := hcExt_inj (mem_filter.mp hDa1).1 (mem_filter.mp hDa2).1 (hca1.trans hca2.symm)
              have hDb_eq : Db1 = Db2 := hcExt_inj (mem_filter.mp hDb1).1 (mem_filter.mp hDb2).1 (hcb1.trans hcb2.symm)
              have hDab : Da1 = Db1 := by
                by_contra hne
                have hsub : ({q₁, q₂} : Block13) ⊆ Da1 ∩ Db1 :=
                  insert_subset (mem_inter.mpr ⟨(mem_filter.mp hDa1).2, (mem_filter.mp hDb1).2⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hDa_eq ▸ (mem_filter.mp hDa2).2, hDb_eq ▸ (mem_filter.mp hDb2).2⟩))
                have hle := (card_le_card hsub).trans (hExt_lin Da1 (mem_filter.mp hDa1).1 Db1 (mem_filter.mp hDb1).1 hne)
                rw [card_pair hq12] at hle; omega
              rw [← hca1, ← hcb1, hDab]
            have hc1_in_q2 : c1 ∈ Forb7 q₂ := by
              by_contra hnot
              have hsub : (Forb7 q₁ ∩ Forb7 q₂) ⊆ insert c2 ((Forb7 q₁ ∩ Forb7 q₂) \ {c1, c2}) := fun x hx => by
                by_cases hx2 : x = c2
                · exact mem_insert.mpr (Or.inl hx2)
                · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hx, fun h => ?_⟩)
                  rcases (by simpa using h : x = c1 ∨ x = c2) with rfl | rfl; exact hnot (mem_inter.mp hx).2; exact hx2 rfl
              have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
            rw [hForbq2_eq] at hc1_in_q2
            obtain ⟨D1, hD1f, hD1c⟩ := mem_image.mp ((mem_insert.mp hc1_in_q2).resolve_left hc12)
            have hD1_nq1 : D1 ∉ Ext.filter fun D => q₁ ∈ D := fun h => hcExt_ne1 D1 (mem_filter.mp h).1 (mem_filter.mp h).2 hD1c
            have hEq1_le2 : (Ext.filter fun D => q₁ ∈ D).card ≤ 2 := by
              have hsub : insert D1 (Ext.filter fun D => q₁ ∈ D) ⊆ (Ext.filter fun D => q₁ ∈ D) ∪ (Ext.filter fun D => q₂ ∈ D) :=
                insert_subset (mem_union_right _ hD1f) subset_union_left
              have hc := (card_le_card hsub).trans hEq12_le3; rw [card_insert_of_notMem hD1_nq1] at hc; omega
            have hFq1_le3 : (Forb7 q₁).card ≤ 3 := by omega
            obtain ⟨m1, hm1M, hq1m1⟩ := mem_biUnion.mp hq1VM
            have hex_wa : ∃ wa ∈ W, m1 = {q₁, wa} := by
              rcases hEq_shape m1 (mem_filter.mpr ⟨hMsub hm1M, fun hW => hq1W (hW hq1m1)⟩) with h12 | ⟨wa, hwaW, h1 | h2⟩
              · exact absurd (h12 ▸ hm1M) h12M
              · exact ⟨wa, hwaW, h1⟩
              · exfalso; have : q₁ ∈ ({q₂, wa} : Block13) := h2 ▸ hq1m1
                rcases (by simpa using this : q₁ = q₂ ∨ q₁ = wa) with h | h; exact hq12 h; exact hq1W (h ▸ hwaW)
            obtain ⟨wa, hwaW, hm1_eq⟩ := hex_wa
            have hwa_ne_w : wa ≠ w := fun h => hwnVM (h ▸ mem_biUnion.mpr ⟨m1, hm1M, hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
            have h1w_B1 : ({q₁, w} : Block13) ∈ B1 := mem_filter.mpr ⟨h1E, by
              have hpos := hL1_1 w hwW h1K
              have hle1 : (Av1 \ Forb7 w).card ≤ 1 := by
                have := card_le_card (subset_union_left (s₁ := Av1 \ Forb7 w) (s₂ := Av2 \ Forb7 w))
                rw [hU_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at this; omega
              dsimp only [Av1] at hpos hle1; rw [k42List7_pair]; omega⟩
            have hdj_er : ∀ m' ∈ M.erase m1, Disjoint ({q₁, w} : Block13) m' := fun m' hm' => disjoint_left.mpr fun z hz1 hzm' => by
              rcases (by simpa using hz1 : z = q₁ ∨ z = w) with rfl | rfl
              · exact disjoint_left.mp (hMmatch m1 hm1M m' (mem_of_mem_erase hm') (mem_erase.mp hm').1.symm) hq1m1 hzm'
              · exact hwnVM (mem_biUnion.mpr ⟨m', mem_of_mem_erase hm', hzm'⟩)
            have hsw := k42_swap_M q₁ q₂ EQQ M Forb7 hMsub hMmatch hM_max m1 hm1M {q₁, w} h1E h1nM hdj_er
            have hM'q_eq : (((insert ({q₁, w} : Block13) (M.erase m1)).biUnion id) ∩ {q₁, q₂}).card = (VM ∩ {q₁, q₂}).card := by
              have h1 : VM ∩ {q₁, q₂} = {q₁, q₂} := inter_eq_right.mpr (insert_subset hq1VM (singleton_subset_iff.mpr hq2VM))
              have h2 : ((insert ({q₁, w} : Block13) (M.erase m1)).biUnion id) ∩ {q₁, q₂} = {q₁, q₂} := by
                refine inter_eq_right.mpr (insert_subset (mem_biUnion.mpr ⟨{q₁, w}, mem_insert_self _ _, mem_insert_self _ _⟩)
                  (singleton_subset_iff.mpr ?_))
                obtain ⟨m2, hm2M, hq2m2⟩ := mem_biUnion.mp hq2VM
                have hm2_ne1 : m2 ≠ m1 := fun h => by
                  have : q₂ ∈ ({q₁, wa} : Block13) := hm1_eq ▸ h ▸ hq2m2
                  rcases (by simpa using this : q₂ = q₁ ∨ q₂ = wa) with h' | h'; exact hq12 h'.symm; exact hq2W (h' ▸ hwaW)
                exact mem_biUnion.mpr ⟨m2, mem_insert_of_mem (mem_erase.mpr ⟨hm2_ne1, hm2M⟩), hq2m2⟩
              rw [h1, h2]
            dsimp only [VM, B7, B1] at hsw h1w_B1 hM'q_eq
            rw [if_pos h1w_B1, hM'q_eq] at hsw
            have hm1_in01 : m1 ∈ B7 ∨ m1 ∈ B1 := by
              by_contra hnot; push Not at hnot; dsimp only [B7, B1] at hnot
              rw [if_neg hnot.1, if_neg hnot.2] at hsw; omega
            rcases hm1_in01 with hm17 | hm11
            · exact k42_at_most_one_B01 W Forb7 hinterW q₁ hFq1_le3 wa hwaW w hwW hwa_ne_w
                (by rw [← hm1_eq, (mem_filter.mp hm17).2]; omega) (by rw [(mem_filter.mp h1w_B1).2])
            · exact k42_at_most_one_B01 W Forb7 hinterW q₁ hFq1_le3 wa hwaW w hwW hwa_ne_w
                (by rw [← hm1_eq, (mem_filter.mp hm11).2]) (by rw [(mem_filter.mp h1w_B1).2])
        obtain ⟨colK, hK1, hK2, hKp⟩ := color_K24_hall_pass q₁ q₂ hq12 W hq1W hq2W K24_rem hK24_shape
          Av1 Av2 Forb7 hAv1 hAv2 hinterW hL1_1 hL1_2 hL2
        rw [hK_eq] at hK1 hK2 hKp
        refine ⟨colK, fun e he x hxe => ?_, hKp⟩
        obtain ⟨w, hwW, rfl | rfl⟩ := hK24_shape e (hK_eq.symm ▸ he)
        · have hc := hK1 w hwW he
          rcases (by simpa using hxe : x = q₁ ∨ x = w) with rfl | rfl
          · exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2
          · exact (mem_sdiff.mp hc).2
        · have hc := hK2 w hwW he
          rcases (by simpa using hxe : x = q₂ ∨ x = w) with rfl | rfl
          · exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2
          · exact (mem_sdiff.mp hc).2
    · exact k42_half1_one_VM Q W q₁ q₂ q₂ q₁ hq12 hq12.symm (pair_comm q₂ q₁) hq1Q hq2Q hq1W hq2W hq2W hq1W hQ_eq hQ6
        EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ Forb7 hForbW_card hForbq1_card hForbq2_card
        hdW_tight hdq2 hdq1 hinterW hinter_qw1 M hMsub hMmatch hList7_pos hB7_hits_q hM_max hq2VM hq1VM
  · by_cases hq2VM : q₂ ∈ VM
    · exact k42_half1_one_VM Q W q₁ q₂ q₁ q₂ hq12 hq12 rfl hq1Q hq2Q hq1W hq2W hq1W hq2W hQ_eq hQ6
        EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ Forb7 hForbW_card hForbq1_card hForbq2_card
        hdW_tight hdq1 hdq2 hinterW hinter_qw1 M hMsub hMmatch hList7_pos hB7_hits_q hM_max hq1VM hq2VM
    · have hEq_empty : Eq_rem = ∅ := by
        ext e; simp only [Eq_rem, mem_sdiff, mem_filter, notMem_empty, iff_false]
        rintro ⟨⟨heEQQ, hnotW⟩, _⟩
        have hex_q : ∃ qa ∈ e, qa ∈ ({q₁, q₂} : Block13) := by
          rcases hEq_shape e (mem_filter.mpr ⟨heEQQ, hnotW⟩) with rfl | ⟨w, _, rfl | rfl⟩
          · exact ⟨q₁, mem_insert_self _ _, mem_insert_self _ _⟩
          · exact ⟨q₁, mem_insert_self _ _, mem_insert_self _ _⟩
          · exact ⟨q₂, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
        obtain ⟨qa, hqa_e, hqa_q⟩ := hex_q
        have hqanVM : qa ∉ VM := by rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl <;> assumption
        obtain ⟨x, hxe, hxne, hxVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
          e heEQQ qa hqa_e hqanVM
        obtain ⟨mx, hmxM, hxmx⟩ := mem_biUnion.mp hxVM
        obtain ⟨a, b, hab, hmxab⟩ := card_eq_two.mp (hEQQ2 mx (hMsub hmxM))
        have hex_y : ∃ y, x ≠ y ∧ mx = {x, y} := by
          rcases (by simpa [hmxab] using hxmx : x = a ∨ x = b) with rfl | rfl
          · exact ⟨b, hab, hmxab⟩
          · exact ⟨a, hab.symm, hmxab.trans (pair_comm _ _)⟩
        obtain ⟨y, hxy, hmx_eq⟩ := hex_y
        have hmxW : mx ⊆ W := fun z hzm => by
          have hzQ := hEQQsub mx (hMsub hmxM) hzm
          have hzVM : z ∈ VM := mem_biUnion.mpr ⟨mx, hmxM, hzm⟩
          rw [hQ_eq] at hzQ
          rcases mem_insert.mp hzQ with rfl | hz'
          · exact absurd hzVM hq1VM
          · rcases mem_insert.mp hz' with rfl | hzW; exact absurd hzVM hq2VM; exact hzW
        have he_eq : e = {qa, x} := (eq_of_subset_of_card_le (insert_subset hqa_e (singleton_subset_iff.mpr hxe))
          (by rw [card_pair hxne.symm, hEQQ2 e heEQQ])).symm
        have hmx_nB1 : mx ∉ B1 := fun h1 =>
          k42_no_qout_WB1 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hQ6 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3
            hExt_lin hExt_disj_EQQ hcovQ Forb7 hForbW_card hForbq1_card hForbq2_card hdW_tight
            M hMsub hMmatch hB7_hits_q hM_max qa hqa_q hqanVM x y hxy (he_eq ▸ heEQQ) (hmx_eq ▸ hmxM) (hmx_eq ▸ hmxW)
            (hmx_eq ▸ (mem_filter.mp h1).2)
        have hmx_nB7 : mx ∉ B7 := fun h7 => by
          obtain ⟨z, hz⟩ := hB7_hits_q mx (hMsub hmxM) (mem_filter.mp h7).2
          have hzW := hmxW (mem_inter.mp hz).1
          rcases (by simpa using (mem_inter.mp hz).2 : z = q₁ ∨ z = q₂) with rfl | rfl <;> contradiction
        have henM : e ∉ M := fun h => hqanVM (mem_biUnion.mpr ⟨e, h, hqa_e⟩)
        have hdj_er : ∀ m' ∈ M.erase mx, Disjoint e m' := fun m' hm' => disjoint_left.mpr fun z hze hzm' => by
          rw [he_eq] at hze
          rcases (by simpa using hze : z = qa ∨ z = x) with rfl | rfl
          · exact hqanVM (mem_biUnion.mpr ⟨m', mem_of_mem_erase hm', hzm'⟩)
          · exact disjoint_left.mp (hMmatch mx hmxM m' (mem_of_mem_erase hm') (mem_erase.mp hm').1.symm) hxmx hzm'
        have hsw := k42_swap_M q₁ q₂ EQQ M Forb7 hMsub hMmatch hM_max mx hmxM e heEQQ henM hdj_er
        have hVMq0 : (VM ∩ {q₁, q₂}).card = 0 := by
          rw [card_eq_zero]; ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨hzV, rfl | rfl⟩; exact hq1VM hzV; exact hq2VM hzV
        have hM'q_pos : 1 ≤ (((insert e (M.erase mx)).biUnion id) ∩ {q₁, q₂}).card :=
          card_pos.mpr ⟨qa, mem_inter.mpr ⟨mem_biUnion.mpr ⟨e, mem_insert_self _ _, hqa_e⟩, hqa_q⟩⟩
        dsimp only [VM, B7, B1] at hsw hmx_nB7 hmx_nB1 hVMq0
        rw [if_neg hmx_nB7, if_neg hmx_nB1, hVMq0] at hsw; omega
      exact ⟨fun _ => 0, fun _ h => absurd (hEq_empty ▸ h) (notMem_empty _), fun _ h => absurd (hEq_empty ▸ h) (notMem_empty _)⟩


set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ Forb7 c1 c2 hc12 cExt hcExt_inj hcExt_ne1 hcExt_ne2 hForbW_eq hForbq1_eq hForbq2_eq hdW_tight hdq1 hdq2 hinterW q12 hinter_qw1 hinter_qw2 hinter_q12_edge hinter_q12_any L7 sc M hMsub hMmatch hList7_pos hB7_hits_q hM_max
  exact eqq_color_k4_2_case2_half1 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ Forb7 c1 c2 hc12 cExt hcExt_inj hcExt_ne1 hcExt_ne2 hForbW_eq hForbq1_eq hForbq2_eq hdW_tight hdq1 hdq2 hinterW hinter_qw1 hinter_qw2 hinter_q12_edge hinter_q12_any M hMsub hMmatch hList7_pos hB7_hits_q hM_max

end
