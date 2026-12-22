import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
open Finset renaming mem_filter → 𝒜,mem_biUnion → 𝒞,mem_sdiff → 𝒢,mem_singleton → 𝒥,disjoint_left → 𝒦,mem_insert → 𝒩,mem_univ → 𝒪,mem_inter → 𝒬,univ → 𝒯,mem_of_mem_erase → 𝒰,card_le_card → 𝒱,card_erase_add_one → 𝒲,notMem_empty → 𝒳,eq_of_subset_of_card_le → 𝒵,card_pos → 𝒶,ne_of_mem_erase → 𝒷,mem_singleton_self → 𝒸,card_sdiff_of_subset → 𝒻,card_insert_of_notMem → 𝒽,singleton_subset_iff → 𝒾,mem_erase → 𝒿,card_pair → 𝓀,card_singleton → 𝓁,card_eq_one → 𝓂,mem_union → 𝓃,erase_subset → 𝓅,pair_comm → 𝓆,empty_subset → 𝓇,sdiff_subset → 𝓈,mem_union_right → 𝓉,sum_le_sum → 𝓊,inter_subset_left → 𝓋,card_eq_two → 𝓌,filter_subset → 𝓍,card_univ → 𝓏,subset_univ → 𝓐,mem_union_left → 𝓑,inter_subset_right → 𝓒,insert_subset → 𝓓,mem_insert_of_mem → 𝓔,card_biUnion_le → 𝓖,card_biUnion → 𝓗,card_empty → 𝓙,mem_insert_self → 𝓚,not_nonempty_iff_eq_empty → 𝓛,nonempty_iff_ne_empty → 𝓜,card_eq_zero → 𝓠,pair_eq_singleton → 𝓢,card_union_le → 𝓣,union_subset → 𝓥,sum_boole → 𝓦,sdiff_subset_sdiff → 𝓧,subset_union_left → 𝓨,card_insert_le → 𝓩,sum_sdiff → 𝓰,sum_pair → 𝓱,sum_congr → 𝓲,ssubset_iff_subset_ne → 𝓳,inter_subset_inter_right → 𝓴,inter_eq_left → 𝓵,exists_mem_notMem_of_card_lt_card → 𝓶,eq_univ_of_card → 𝓷,disjoint_iff_inter_eq_empty → 𝓸,card_union_of_disjoint → 𝓹,card_lt_card → 𝓺,card → 𝓻,add_sum_erase → 𝓼
open Fintype renaming card_fin → 𝓎
open Function renaming update_of_ne → 𝒴,update_self → 𝒹,update → 𝓘
open Nat renaming cast_id → 𝓪,add_le_add_right → 𝓫,pos_of_ne_zero → 𝓬,find_spec → 𝓭,add_zero → 𝓮


/-!
# Purely Analytic Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H1`

Closes the `n = 12` full-support `χ(L_{≥3}) = 4` core with `∃ v, deg_{L_2}(v) = 9`, `b_max ∈ {4, 5}`,
and `¬ 3-colorable(L_{≥3})` unconditionally via two purely analytic regimes:

1. **Regime 1 (Doubly-blocked `V_9` triple → `k = 5` color-class split)**:
   If some `v ∈ V_9` (unique `3`-block `B_v`, color `c_0`) has at least two colors
   `c_1 ≠ c_2` in `Fin 4 \ {c_0}` covering `W = Fin 12 \ B_v`:
   - `|B_v ∩ V_9| ≤ 2` (by `no_blocked_of_full_v9_triple`, using `b_max ≥ 4` and `¬ 3-colorable`),
   - every `w ∈ W` has `deg_{L_2}(w) ≤ 7`, and every `w ∈ W_7` misses `S_{c_0}` and `S_{c_3}`,
   - splitting `C_{c_1}` into `{B_1}` (color `4`) and `C_{c_1} \ {B_1}` (color `c_1`) gives a
     proper `5`-coloring; a maximal matching `N_{c_0}` on `W_7` leaves an independent set
     `R_0` of size `≤ 3` inside a single `3`-block, `N_{c_1}` and `N_4` cover `A = B_v ∩ V_9`
     twice while hitting `R_0` at least once (`|R_1| ≤ 2`), and `N_{c_3}` matches `A` with `R_1`
     so the remaining degree-`7` tight set is either `⊆ B_v` (edgeless) or `⊆ (B_v \ A) ∪ {r*}`
     (a star over an independent set, hence acyclic). Closed by `color_of_match_absorb_fournier_12`.

2. **Regime 2 (Every `v ∈ V_9` has `≤ 1` blocked color → `V_9`-covering + Minimum-Tight-Set Acyclicity)**:
   - First, `color_of_v9_cover_12` proves universally that whenever four matchings `N_0..N_3`
     (`N_c ⊆ L_2[Fin 12 \ S_c]`) cover `V_9`, taking a pairwise-edge-disjoint 4-matching with
     `Δ(L_2 \ ⋃ N_c) ≤ 8` that **minimizes** `|T_rem|` (`T_rem = {v : deg = 8}`) automatically
     makes `T_rem` acyclic: every edge `{u, v}` in `T_rem` forces `u, v ∈ V_9` with disjoint
     `(block-color, hit-color)` pairs partitioning `Fin 4`, same-pair vertices share `(c, h)`,
     and local 1-edge / 2-edge swaps rule out any `K_{2,2}` (forcing 4 distinct vertices in a
     `3`-block). Closed by `color_of_match_absorb_fournier_12` with `k = 4`.
   - Second, `exists_v9_cover_regime2` constructs a 4-matching cover of `V_9` in both
     Regime 2a (some `v ∈ V_9` has `1` blocked color) and Regime 2b (every `v ∈ V_9` has `0`
     blocked colors) via two maximal matchings on `V_9` plus the full-`V_9` triple sparsity lemma.
-/

section

namespace E19H3R1H1Proof

open Finset
open scoped Classical

/- ### Part 1: Basic Linear-Space, Support, and Matching Helpers -/

private abbrev L3 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun e => e.card = 2

private abbrev deg2 (L : Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev V9 (L : Finset (Finset (Fin 12))) : Finset (Fin 12) :=
  𝒯.filter           fun v : Fin 12 => deg2 L v = 9

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  ((L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c).biUnion id

private abbrev freeSet {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  𝒯           \ supp L c3 c

private lemma fin4_exhaust (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : Fin 4) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  have hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
    rw [𝒽                            (by simp [hab, hac, had]),
      𝒽                            (by simp [hbc, hbd]),
      𝓀                hcd]
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = 𝒯           :=
    𝓷                      _ (by simpa using hcard)
  have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact 𝒪               x
  simp only [𝒩                , 𝒥                   ] at hx
  exact hx

private lemma mem_supp_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (v : Fin 12) :
    v ∈ supp L c3 c ↔ ∃ (b : Finset (Fin 12)) (hb : b ∈ L3 L), v ∈ b ∧ c3 ⟨b, hb⟩ = c := by
  simp only [supp, 𝒞                 , 𝒜                , id_eq]
  constructor
  · rintro ⟨b, ⟨hb, _, hc⟩, hvb⟩; exact ⟨b, hb, hvb, hc⟩
  · rintro ⟨b, hb, hvb, hc⟩; exact ⟨b, ⟨hb, hb, hc⟩, hvb⟩

private lemma disjoint_of_same_color {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {A B : ↑(L3 L)} (hne : A ≠ B) (heq : c3 A = c3 B) : Disjoint A.1 B.1 := by
  rw [𝓸                                 ]
  by_contra hne_int
  exact hc3 A B hne (𝓜.mpr                            hne_int) heq

private lemma deg2_le_9 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12) (v : Fin 12) : deg2 L v ≤ 9 :=
  E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v

private lemma deg_ge8_unique (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {v : Fin 12} (h8 : 8 ≤ deg2 L v) :
    ∃ b ∈ L3 L, v ∈ b ∧ b.card + deg2 L v = 12 ∧ ∀ b' ∈ L3 L, v ∈ b' → b' = b := by
  obtain ⟨hcard1, hsum⟩ := E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v h8
  obtain ⟨b, hb⟩ := 𝓂.mp                  hcard1
  have hbmem : b ∈ (L3 L).filter (fun b => v ∈ b) := by rw [hb]; exact 𝒸                         b
  obtain ⟨hbL3, hvb⟩ := 𝒜.mp                 hbmem
  refine ⟨b, hbL3, hvb, hsum b hbL3 hvb, fun b' hb' hvb' => ?_⟩
  have hb'mem : b' ∈ (L3 L).filter (fun b => v ∈ b) := 𝒜.mpr                 ⟨hb', hvb'⟩
  rw [hb] at hb'mem
  exact 𝒥.mp                    hb'mem

private lemma pair_mem_L2_of_unique_not_mem (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v w : Fin 12} {b : Finset (Fin 12)}
    (hvb : v ∈ b) (hwb : w ∉ b)
    (huniq : ∀ b' ∈ L3 L, v ∈ b' → b' = b) :
    ({v, w} : Finset (Fin 12)) ∈ L2 L := by
  have hvw : v ≠ w := fun h => hwb (h ▸ hvb)
  obtain ⟨e, heL, hve, hwe⟩ := hcov v w hvw
  have h2 := hsize e heL
  have he2 : e.card = 2 := by
    by_contra hne2
    have he3 : e ∈ L3 L := 𝒜.mpr                 ⟨heL, by omega⟩
    exact hwb (huniq e he3 hve ▸ hwe)
  have hsub : ({v, w} : Finset (Fin 12)) ⊆ e := by
    intro z hz; simp only [𝒩                , 𝒥                   ] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : ({v, w} : Finset (Fin 12)) = e :=
    𝒵                              hsub (by rw [𝓀                hvw, he2])
  rw [heq]; exact 𝒜.mpr                 ⟨heL, he2⟩

private lemma pair_mem_L2_of_v9_not_mem (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {v w : Fin 12} {b : Finset (Fin 12)} (hv9 : v ∈ V9 L) (hbL3 : b ∈ L3 L)
    (hvb : v ∈ b) (hwb : w ∉ b) :
    ({v, w} : Finset (Fin 12)) ∈ L2 L := by
  have hdeg9 : deg2 L v = 9 := (𝒜.mp                 hv9).2
  obtain ⟨b0, hb0L3, hvb0, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L v)
  have hbeq : b = b0 := huniq b hbL3 hvb
  subst hbeq
  exact pair_mem_L2_of_unique_not_mem L hsize hcov hvb hwb huniq

private lemma unique_color_of_deg_ge8 {k : ℕ} (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (c3 : ↑(L3 L) → Fin k)
    {v : Fin 12} (h8 : 8 ≤ deg2 L v) :
    ∃ c : Fin k, v ∈ supp L c3 c ∧ ∀ c' : Fin k, v ∈ supp L c3 c' → c' = c := by
  obtain ⟨b, hbL3, hvb, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 h8
  refine ⟨c3 ⟨b, hbL3⟩, (mem_supp_iff L c3 _ v).mpr ⟨b, hbL3, hvb, rfl⟩, fun c' hc' => ?_⟩
  obtain ⟨b', hb'L3, hvb', hcc'⟩ := (mem_supp_iff L c3 c' v).mp hc'
  have hbeq : b' = b := huniq b' hb'L3 hvb'
  subst hbeq
  exact hcc'.symm

private lemma deg_le_7_of_two_supp {k : ℕ} (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin k)
    {v : Fin 12} {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂)
    (h1 : v ∈ supp L c3 c₁) (h2 : v ∈ supp L c3 c₂) :
    deg2 L v ≤ 7 ∧
      (deg2 L v = 7 →
        ∃ (b₁ b₂ : Finset (Fin 12)) (hb₁ : b₁ ∈ L3 L) (hb₂ : b₂ ∈ L3 L),
          v ∈ b₁ ∧ v ∈ b₂ ∧ b₁.card = 3 ∧ b₂.card = 3 ∧
          c3 ⟨b₁, hb₁⟩ = c₁ ∧ c3 ⟨b₂, hb₂⟩ = c₂ ∧
          ∀ b ∈ L3 L, v ∈ b → b = b₁ ∨ b = b₂) := by
  obtain ⟨b₁, hb₁, hvb₁, hc₁⟩ := (mem_supp_iff L c3 c₁ v).mp h1
  obtain ⟨b₂, hb₂, hvb₂, hc₂⟩ := (mem_supp_iff L c3 c₂ v).mp h2
  have hbne : b₁ ≠ b₂ := fun h => hne (by subst h; exact hc₁.symm.trans hc₂)
  set S3 := L.filter (fun b => 3 ≤ b.card ∧ v ∈ b)
  have hb₁S : b₁ ∈ S3 := 𝒜.mpr                 ⟨(𝒜.mp                 hb₁).1, (𝒜.mp                 hb₁).2, hvb₁⟩
  have hb₂S : b₂ ∈ S3 := 𝒜.mpr                 ⟨(𝒜.mp                 hb₂).1, (𝒜.mp                 hb₂).2, hvb₂⟩
  have hsub : ({b₁, b₂} : Finset (Finset (Fin 12))) ⊆ S3 := by
    intro a ha; simp only [𝒩                , 𝒥                   ] at ha
    rcases ha with rfl | rfl <;> assumption
  have hdeg : deg2 L v + ∑ a ∈ S3, (a.card - 1) = 11 :=
    E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hsum_pair : ∑ a ∈ ({b₁, b₂} : Finset (Finset (Fin 12))), (a.card - 1) =
      (b₁.card - 1) + (b₂.card - 1) := by
    rw [𝓱               hbne]
  have hsum_split := 𝓰                hsub (f := fun a : Finset (Fin 12) => a.card - 1)
  have hb₁3 : 3 ≤ b₁.card := (𝒜.mp                 hb₁).2
  have hb₂3 : 3 ≤ b₂.card := (𝒜.mp                 hb₂).2
  have hrem_ge : 2 * (S3 \ {b₁, b₂}).card ≤ ∑ a ∈ S3 \ {b₁, b₂}, (a.card - 1) := by
    calc 2 * (S3 \ {b₁, b₂}).card = ∑ _a ∈ S3 \ {b₁, b₂}, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ S3 \ {b₁, b₂}, (a.card - 1) := 𝓊                 fun a ha => by
          have := (𝒜.mp                 (𝒢.mp                ha).1).2.1; omega
  refine ⟨by omega, fun h7 => ?_⟩
  have hcard0 : (S3 \ {b₁, b₂}).card = 0 := by omega
  have hemp : S3 \ {b₁, b₂} = ∅ := 𝓠.mp                   hcard0
  refine ⟨b₁, b₂, hb₁, hb₂, hvb₁, hvb₂, by omega, by omega, hc₁, hc₂, fun b hbL3 hvb => ?_⟩
  have hbS : b ∈ S3 := 𝒜.mpr                 ⟨(𝒜.mp                 hbL3).1, (𝒜.mp                 hbL3).2, hvb⟩
  by_contra hnot
  push Not at hnot
  have hmem : b ∈ S3 \ {b₁, b₂} := 𝒢.mpr                ⟨hbS, by simp [hnot.1, hnot.2]⟩
  rw [hemp] at hmem
  exact 𝒳                   _ hmem

private lemma deg_le_7_of_mem_triple_not_v9 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B : Finset (Fin 12)} (hBL3 : B ∈ L3 L) (hB3 : B.card = 3)
    {u : Fin 12} (huB : u ∈ B) (hu9 : u ∉ V9 L) :
    deg2 L u ≤ 7 := by
  have hle9 : deg2 L u ≤ 9 := deg2_le_9 L hsize hlin hcov hw12 u
  have hne9 : deg2 L u ≠ 9 := fun h => hu9 (𝒜.mpr                 ⟨𝒪               _, h⟩)
  by_contra hgt
  have h8 : deg2 L u = 8 := by omega
  have hsum : B.card + deg2 L u = 12 :=
    (E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 u (by change 8 ≤ deg2 L u; omega)).2 B hBL3 huB
  omega

/-- Bipartite matching covering all of `A` into `B` (prioritizing `P ⊆ B`), given every pair
`{a, b}` (`a ∈ A, b ∈ B`) is in `E`. -/
private lemma bipartite_matching_prioritize (E : Finset (Finset (Fin 12))) :
    ∀ (m : ℕ) (A B P : Finset (Fin 12)), A.card = m →
      Disjoint A B → P ⊆ B → A.card ≤ B.card →
      (∀ a ∈ A, ∀ b ∈ B, ({a, b} : Finset (Fin 12)) ∈ E) →
      ∃ M : Finset (Finset (Fin 12)),
        M ⊆ E ∧
        (∀ e ∈ M, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        A ⊆ M.biUnion id ∧
        (A.Nonempty → P.Nonempty → ∃ p ∈ P, p ∈ M.biUnion id) := by
  intro m
  induction m with
  | zero =>
    intro A B P hAm _ _ _ _
    have hA0 : A = ∅ := 𝓠.mp                   hAm
    refine ⟨∅, 𝓇                   _, fun _ h => (𝒳                   _ h).elim,
      fun _ h => (𝒳                   _ h).elim, by simp [hA0], fun hAne _ => by simp [hA0] at hAne⟩
  | succ m ih =>
    intro A B P hAm hAB hPB hle hE
    have hAne : A.Nonempty := 𝒶.mp               (by omega)
    obtain ⟨a, haA⟩ := hAne
    have hBne : B.Nonempty := 𝒶.mp               (by omega)
    obtain ⟨b, hbB, hpickP⟩ : ∃ b ∈ B, (P.Nonempty → b ∈ P) := by
      by_cases hPne : P.Nonempty
      · obtain ⟨p, hpP⟩ := hPne; exact ⟨p, hPB hpP, fun _ => hpP⟩
      · obtain ⟨b, hbB⟩ := hBne; exact ⟨b, hbB, fun h => (hPne h).elim⟩
    have hab : a ≠ b := fun h => 𝒦.mp                    hAB haA (h ▸ hbB)
    have hA'_card : (A.erase a).card = m := by have := 𝒲                         haA; omega
    have hB'_card : (A.erase a).card ≤ (B.erase b).card := by
      have := 𝒲                         haA
      have := 𝒲                         hbB
      omega
    have hdisj' : Disjoint (A.erase a) (B.erase b) :=
      hAB.mono (𝓅                   _ _) (𝓅                   _ _)
    have hPB' : P.erase b ⊆ B.erase b := fun z hz =>
      𝒿.mpr                ⟨𝒷                      hz, hPB (𝒰                       hz)⟩
    obtain ⟨M', hM'E, hM'ep, hM'disj, hM'cov, _⟩ :=
      ih (A.erase a) (B.erase b) (P.erase b) hA'_card hdisj' hPB' hB'_card
        (fun x hx y hy => hE x (𝒰                       hx) y (𝒰                       hy))
    refine ⟨insert {a, b} M', ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases 𝒩.mp                 he with rfl | he'
      · exact hE a haA b hbB
      · exact hM'E he'
    · intro e he
      rcases 𝒩.mp                 he with rfl | he'
      · exact ⟨a, haA, b, hbB, rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := hM'ep e he'
        exact ⟨x, 𝒰                       hx, y, 𝒰                       hy, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne
      rcases 𝒩.mp                 he₁ with rfl | he₁' <;>
      rcases 𝒩.mp                 he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · obtain ⟨x, hx, y, hy, rfl⟩ := hM'ep e₂ he₂'
        rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · exact (𝒷                      hx) rfl
        · exact 𝒦.mp                    hAB haA (𝒰                       hy)
        · exact 𝒦.mp                    hAB (𝒰                       hx) hbB
        · exact (𝒷                      hy) rfl
      · obtain ⟨x, hx, y, hy, rfl⟩ := hM'ep e₁ he₁'
        rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · exact (𝒷                      hx) rfl
        · exact 𝒦.mp                    hAB (𝒰                       hx) hbB
        · exact 𝒦.mp                    hAB haA (𝒰                       hy)
        · exact (𝒷                      hy) rfl
      · exact hM'disj e₁ he₁' e₂ he₂' hne
    · intro x hxA
      by_cases hxa : x = a
      · subst hxa
        exact 𝒞.mpr                  ⟨{x, b}, 𝓚                      _ _, by simp⟩
      · obtain ⟨e, heM', hxe⟩ := 𝒞.mp                  (hM'cov (𝒿.mpr                ⟨hxa, hxA⟩))
        exact 𝒞.mpr                  ⟨e, 𝓔                        heM', hxe⟩
    · intro _ hPne
      exact ⟨b, hpickP hPne, 𝒞.mpr                  ⟨{a, b}, 𝓚                      _ _, by simp⟩⟩

private lemma forest_of_indep_union_opt (E : Finset (Finset (Fin 12)))
    (h2 : ∀ e ∈ E, e.card = 2)
    (I : Finset (Fin 12)) (hI : ∀ e ∈ E, ¬ (e ⊆ I))
    (r : Fin 12) :
    ∀ B : Finset (Fin 12), B ⊆ insert r I → B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hB hBne
  by_cases hBI : (B ∩ I).Nonempty
  · obtain ⟨x, hx⟩ := hBI
    obtain ⟨hxB, hxI⟩ := 𝒬.mp                hx
    refine ⟨x, hxB, ?_⟩
    have hsub : E.filter (fun e => x ∈ e ∧ e ⊆ B) ⊆ {({x, r} : Finset (Fin 12))} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := 𝒜.mp                 he
      obtain ⟨u, v, huv, rfl⟩ := 𝓌.mp                  (h2 e heE)
      simp only [𝒩                , 𝒥                   ] at hxe ⊢
      rcases hxe with rfl | rfl
      · have hvB : v ∈ B := heB (by simp)
        have hvr : v = r := by
          rcases 𝒩.mp                 (hB hvB) with rfl | hvI
          · rfl
          · exfalso; apply hI {x, v} heE
            intro z hz; simp only [𝒩                , 𝒥                   ] at hz
            rcases hz with rfl | rfl <;> assumption
        subst hvr; rfl
      · have huB : u ∈ B := heB (by simp)
        have hur : u = r := by
          rcases 𝒩.mp                 (hB huB) with rfl | huI
          · rfl
          · exfalso; apply hI {u, x} heE
            intro z hz; simp only [𝒩                , 𝒥                   ] at hz
            rcases hz with rfl | rfl <;> assumption
        rw [hur]; exact 𝓆                r x
    exact (𝒱                   hsub).trans (by simp)
  · rw [𝓛                               ] at hBI
    obtain ⟨x, hxB⟩ := hBne
    have hB_sub : B ⊆ {r} := by
      intro z hzB
      rcases 𝒩.mp                 (hB hzB) with rfl | hzI
      · exact 𝒸                         _
      · exfalso
        have : z ∈ B ∩ I := 𝒬.mpr                ⟨hzB, hzI⟩
        rw [hBI] at this; exact 𝒳                   _ this
    refine ⟨x, hxB, ?_⟩
    have hemp : E.filter (fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      ext e; simp only [𝒜                , 𝒳                  , iff_false]
      rintro ⟨heE, _, heB⟩
      have h1 : e.card ≤ 1 := (𝒱                   (heB.trans hB_sub)).trans (by simp)
      have h2e := h2 e heE
      omega
    rw [hemp, 𝓙                ]; omega

/- ### Part 2: Full-`V_9` Triple Structural Lemmas -/

/-- If a `3`-block `Bv` has all `3` vertices in `V_9`, then every other block of `L_{≥3}` lies
in `W = univ \ Bv`, and no color `c ≠ c3(Bv)` can cover all of `W`. -/
private lemma no_blocked_of_full_v9_triple (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hex4 : ∃ b ∈ L, 4 ≤ b.card)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {Bv : Finset (Fin 12)} (hBvL3 : Bv ∈ L3 L) (hBv3 : Bv.card = 3)
    (hBv9 : Bv ⊆ V9 L) (c : Fin 4) (hc : c ≠ c3 ⟨Bv, hBvL3⟩) :
    ¬ (𝒯           \ Bv ⊆ supp L c3 c) := by
  intro hWsub
  set W := (𝒯           : Finset (Fin 12)) \ Bv
  have hWcard : W.card = 9 := by
    rw [𝒻                           (𝓐                  _), 𝓏               , 𝓎               , hBv3]
  have hdisj_other : ∀ b ∈ L3 L, b ≠ Bv → b ⊆ W := by
    intro b hbL3 hne z hzb
    refine 𝒢.mpr                ⟨𝒪               _, fun hzBv => ?_⟩
    have hz9 : deg2 L z = 9 := (𝒜.mp                 (hBv9 hzBv)).2
    obtain ⟨b0, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L z)
    exact hne ((huniq b hbL3 hzb).trans (huniq Bv hBvL3 hzBv).symm)
  set Cc := (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
  have hCc_sub : ∀ b ∈ Cc, b ⊆ W := fun b hb => by
    obtain ⟨hbL3, _, hcb⟩ := 𝒜.mp                 hb
    exact hdisj_other b hbL3 (fun h => hc (by subst h; exact hcb.symm))
  have hCc_disj : (Cc : Set (Finset (Fin 12))).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨haL3, _, hca⟩ := 𝒜.mp                 ha
    obtain ⟨hbL3, _, hcb⟩ := 𝒜.mp                 hb
    exact disjoint_of_same_color L c3 hc3 (fun h => hab (Subtype.mk.inj h)) (hca.trans hcb.symm)
  have hSc_eq : supp L c3 c = W := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨b, hbCc, hzb⟩ := 𝒞.mp                  hz
      exact hCc_sub b hbCc hzb
    · exact hWsub
  have hsum_Cc : ∑ b ∈ Cc, b.card = 9 := by
    have := 𝓗                   hCc_disj
    change (supp L c3 c).card = ∑ b ∈ Cc, b.card at this
    rw [← this, hSc_eq, hWcard]
  have hCc_le3 : Cc.card ≤ 3 := by
    have hge : 3 * Cc.card ≤ ∑ b ∈ Cc, b.card := by
      calc 3 * Cc.card = ∑ _b ∈ Cc, 3 := by simp [mul_comm]
        _ ≤ ∑ b ∈ Cc, b.card := 𝓊                 fun b hb => (𝒜.mp                 (𝒜.mp                 hb).1).2
    omega
  obtain ⟨B4, hB4L, hB4c⟩ := hex4
  have hB4L3 : B4 ∈ L3 L := 𝒜.mpr                 ⟨hB4L, by omega⟩
  have hB4ne : B4 ≠ Bv := fun h => by subst h; omega
  have hB4W : B4 ⊆ W := hdisj_other B4 hB4L3 hB4ne
  by_cases hB4Cc : B4 ∈ Cc
  · have hCc_le2 : Cc.card ≤ 2 := by
      have hsp := 𝓼                    Cc (fun b => b.card) hB4Cc
      have her : 3 * (Cc.erase B4).card ≤ ∑ b ∈ Cc.erase B4, b.card := by
        calc 3 * (Cc.erase B4).card = ∑ _b ∈ Cc.erase B4, 3 := by simp [mul_comm]
          _ ≤ ∑ b ∈ Cc.erase B4, b.card := 𝓊                 fun b hb =>
              (𝒜.mp                 (𝒜.mp                 (𝒰                       hb)).1).2
      have hce := 𝒲                         hB4Cc
      omega
    -- Every block in L3 is either Bv or in Cc, so L3 is 1-colorable (hence 3-colorable)!
    have hL3_all : ∀ b ∈ L3 L, b = Bv ∨ b ∈ Cc := by
      intro b hbL3
      by_cases h1 : b = Bv
      · exact Or.inl h1
      · by_cases h2 : b ∈ Cc
        · exact Or.inr h2
        · exfalso
          have hbW : b ⊆ W := hdisj_other b hbL3 h1
          have hb_eq : b = Cc.biUnion (fun a => b ∩ a) := by
            ext z; simp only [𝒞                 , 𝒬               ]
            constructor
            · intro hzb
              have hzS : z ∈ supp L c3 c := hSc_eq ▸ hbW hzb
              obtain ⟨a, haCc, hza⟩ := 𝒞.mp                  hzS
              exact ⟨a, haCc, hzb, hza⟩
            · rintro ⟨_, _, hzb, _⟩; exact hzb
          have hcard_le : b.card ≤ ∑ a ∈ Cc, (b ∩ a).card := by
            conv_lhs => rw [hb_eq]
            exact 𝓖                     
          have hsum_le : ∑ a ∈ Cc, (b ∩ a).card ≤ Cc.card := by
            calc ∑ a ∈ Cc, (b ∩ a).card ≤ ∑ _a ∈ Cc, 1 := 𝓊                 fun a ha => by
                  have hne' : b ≠ a := fun h => h2 (h ▸ ha)
                  exact hlin b (𝒜.mp                 hbL3).1 a
                    (𝒜.mp                 (𝒜.mp                 ha).1).1 hne'
              _ = Cc.card := by simp
          have hb3 : 3 ≤ b.card := (𝒜.mp                 hbL3).2
          omega
    -- Contradict hno3: constant 0 coloring is proper on L3!
    refine hno3 ⟨fun _ => 0, fun A B hne hmeet _ => ?_⟩
    obtain ⟨z, hz⟩ := hmeet
    have hzA : z ∈ A.1 := (𝒬.mp                hz).1
    have hzB : z ∈ B.1 := (𝒬.mp                hz).2
    rcases hL3_all A.1 A.2 with hA | hA <;> rcases hL3_all B.1 B.2 with hB | hB
    · exact hne (Subtype.ext (hA.trans hB.symm))
    · exact (𝒢.mp                (hCc_sub B.1 hB hzB)).2 (hA ▸ hzA)
    · exact (𝒢.mp                (hCc_sub A.1 hA hzA)).2 (hB ▸ hzB)
    · exact 𝒦.mp                    (hCc_disj hA hB (fun h => hne (Subtype.ext h))) hzA hzB
  · -- B4 ∉ Cc: B4 ⊆ W = ⋃ Cc, hits each a ∈ Cc in ≤ 1 vertex, so 4 ≤ |B4| ≤ |Cc| ≤ 3!
    have hB4_eq : B4 = Cc.biUnion (fun a => B4 ∩ a) := by
      ext z; simp only [𝒞                 , 𝒬               ]
      constructor
      · intro hzB4
        have hzS : z ∈ supp L c3 c := hSc_eq ▸ hB4W hzB4
        obtain ⟨a, haCc, hza⟩ := 𝒞.mp                  hzS
        exact ⟨a, haCc, hzB4, hza⟩
      · rintro ⟨_, _, hzB4, _⟩; exact hzB4
    have hcard_le : B4.card ≤ ∑ a ∈ Cc, (B4 ∩ a).card := by
      conv_lhs => rw [hB4_eq]
      exact 𝓖                     
    have hsum_le : ∑ a ∈ Cc, (B4 ∩ a).card ≤ Cc.card := by
      calc ∑ a ∈ Cc, (B4 ∩ a).card ≤ ∑ _a ∈ Cc, 1 := 𝓊                 fun a ha => by
            have hne' : B4 ≠ a := fun h => hB4Cc (h ▸ ha)
            exact hlin B4 hB4L a (𝒜.mp                 (𝒜.mp                 ha).1).1 hne'
        _ = Cc.card := by simp
    omega

/-- If a `3`-block `Bv` has `Bv ⊆ V_9` (color `c0`) and some color `ca ≠ c0` leaves only `1`
free vertex `w0` outside `Bv` (`(freeSet ca \ Bv).card = 1`), then:
1. Every block `b ∈ L_{≥3} \ ({Bv} ∪ C_{ca})` has `b.card = 3` and `w0 ∈ b`.
2. Every other color `c' ∉ {c0, ca}` has `(supp c').card ≤ 3` and `6 ≤ (freeSet c' \ Bv).card`.
3. `(V9 \ Bv).card ≤ 3`. -/
private lemma sparse_of_full_v9_triple_one_free (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {Bv : Finset (Fin 12)} (hBvL3 : Bv ∈ L3 L) (hBv3 : Bv.card = 3)
    (hBv9 : Bv ⊆ V9 L) {ca : Fin 4} (hca : ca ≠ c3 ⟨Bv, hBvL3⟩)
    (h1free : (freeSet L c3 ca \ Bv).card = 1) :
    ∃ w0 : Fin 12, freeSet L c3 ca \ Bv = {w0} ∧
      (∀ b ∈ L3 L, b ≠ Bv → (∀ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ ca) → b.card = 3 ∧ w0 ∈ b) ∧
      (∀ c' : Fin 4, c' ≠ c3 ⟨Bv, hBvL3⟩ → c' ≠ ca →
        (supp L c3 c').card ≤ 3 ∧ 6 ≤ (freeSet L c3 c' \ Bv).card) ∧
      (V9 L \ Bv).card ≤ 3 := by
  set W := (𝒯           : Finset (Fin 12)) \ Bv
  have hWcard : W.card = 9 := by
    rw [𝒻                           (𝓐                  _), 𝓏               , 𝓎               , hBv3]
  have hdisj_other : ∀ b ∈ L3 L, b ≠ Bv → b ⊆ W := by
    intro b hbL3 hne z hzb
    refine 𝒢.mpr                ⟨𝒪               _, fun hzBv => ?_⟩
    have hz9 : deg2 L z = 9 := (𝒜.mp                 (hBv9 hzBv)).2
    obtain ⟨b0, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L z)
    exact hne ((huniq b hbL3 hzb).trans (huniq Bv hBvL3 hzBv).symm)
  set Cca := (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = ca
  have hCca_sub : ∀ b ∈ Cca, b ⊆ W := fun b hb => by
    obtain ⟨hbL3, _, hcb⟩ := 𝒜.mp                 hb
    exact hdisj_other b hbL3 (fun h => hca (by subst h; exact hcb.symm))
  have hCca_disj : (Cca : Set (Finset (Fin 12))).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨haL3, _, hca'⟩ := 𝒜.mp                 ha
    obtain ⟨hbL3, _, hcb'⟩ := 𝒜.mp                 hb
    exact disjoint_of_same_color L c3 hc3 (fun h => hab (Subtype.mk.inj h)) (hca'.trans hcb'.symm)
  have hSca_subW : supp L c3 ca ⊆ W := by
    intro z hz; obtain ⟨b, hb, hzb⟩ := 𝒞.mp                  hz; exact hCca_sub b hb hzb
  have hfree_eq : freeSet L c3 ca \ Bv = W \ supp L c3 ca := by
    ext z; simp only [freeSet, W, 𝒢               , 𝒪              , true_and]; tauto
  obtain ⟨w0, hw0_eq⟩ := 𝓂.mp                  h1free
  have hw0_mem : w0 ∈ W \ supp L c3 ca := by
    rw [← hfree_eq, hw0_eq]; exact 𝒸                         w0
  have hSca_card : (supp L c3 ca).card = 8 := by
    have := 𝒻                           hSca_subW
    rw [← hfree_eq, h1free, hWcard] at this
    omega
  have hsum_Cca : ∑ b ∈ Cca, b.card = 8 := by
    have := 𝓗                   hCca_disj
    change (supp L c3 ca).card = ∑ b ∈ Cca, b.card at this
    omega
  have hCca_card : Cca.card = 2 := by
    have hge : 3 * Cca.card ≤ ∑ b ∈ Cca, b.card := by
      calc 3 * Cca.card = ∑ _b ∈ Cca, 3 := by simp [mul_comm]
        _ ≤ ∑ b ∈ Cca, b.card := 𝓊                 fun b hb =>
            (𝒜.mp                 (𝒜.mp                 hb).1).2
    have hle : ∑ b ∈ Cca, b.card ≤ 5 * Cca.card := by
      calc ∑ b ∈ Cca, b.card ≤ ∑ _b ∈ Cca, 5 := 𝓊                 fun b hb =>
            hle5 b (𝒜.mp                 (𝒜.mp                 hb).1).1
        _ = 5 * Cca.card := by simp [mul_comm]
    omega
  have hother : ∀ b ∈ L3 L, b ≠ Bv → (∀ hb : b ∈ L3 L, c3 ⟨b, hb⟩ ≠ ca) → b.card = 3 ∧ w0 ∈ b := by
    intro b hbL3 hne hne_ca
    have hbW : b ⊆ W := hdisj_other b hbL3 hne
    have hb_eq : b ⊆ Cca.biUnion (fun a => b ∩ a) ∪ (b ∩ {w0}) := by
      intro z hzb
      by_cases hzS : z ∈ supp L c3 ca
      · obtain ⟨a, ha, hza⟩ := 𝒞.mp                  hzS
        exact 𝓑                     _ (𝒞.mpr                  ⟨a, ha, 𝒬.mpr                ⟨hzb, hza⟩⟩)
      · have hz_in : z ∈ W \ supp L c3 ca := 𝒢.mpr                ⟨hbW hzb, hzS⟩
        rw [← hfree_eq, hw0_eq] at hz_in
        exact 𝓉                      _ (𝒬.mpr                ⟨hzb, hz_in⟩)
    have hcard_le : b.card ≤ (∑ a ∈ Cca, (b ∩ a).card) + (b ∩ {w0}).card :=
      (𝒱                   hb_eq).trans
        ((𝓣                    _ _).trans (𝓫                    𝓖                      _))
    have hsum_le : ∑ a ∈ Cca, (b ∩ a).card ≤ Cca.card := by
      calc ∑ a ∈ Cca, (b ∩ a).card ≤ ∑ _a ∈ Cca, 1 := 𝓊                 fun a ha => by
            have hne' : b ≠ a := fun h => by
              subst h; obtain ⟨_, _, hc'⟩ := 𝒜.mp                 ha; exact hne_ca hbL3 hc'
            exact hlin b (𝒜.mp                 hbL3).1 a
              (𝒜.mp                 (𝒜.mp                 ha).1).1 hne'
        _ = Cca.card := by simp
    have hcap1 : (b ∩ {w0}).card ≤ 1 := (𝒱                   𝓒                        ).trans (by simp)
    have hb3 : 3 ≤ b.card := (𝒜.mp                 hbL3).2
    have hcap_eq1 : (b ∩ {w0}).card = 1 := by omega
    obtain ⟨z, hz⟩ := 𝒶.mp               (by omega : 0 < (b ∩ {w0}).card)
    have hzw : z = w0 := 𝒥.mp                    (𝒬.mp                hz).2
    exact ⟨by omega, hzw ▸ (𝒬.mp                hz).1⟩
  refine ⟨w0, hw0_eq, hother, ?_, ?_⟩
  · intro c' hc'0 hc'a
    set Cc' := (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c'
    have hCc'_le1 : Cc'.card ≤ 1 := by
      by_contra hgt
      obtain ⟨b₁, hb₁⟩ := 𝒶.mp               (by omega : 0 < Cc'.card)
      obtain ⟨b₂, hb₂'⟩ := 𝒶.mp               (by have := 𝒲                         hb₁; omega : 0 < (Cc'.erase b₁).card)
      have hb₂ : b₂ ∈ Cc' := 𝒰                       hb₂'
      have hne : b₁ ≠ b₂ := (𝒷                      hb₂').symm
      obtain ⟨hb₁L3, _, hc₁⟩ := 𝒜.mp                 hb₁
      obtain ⟨hb₂L3, _, hc₂⟩ := 𝒜.mp                 hb₂
      have hw1 : w0 ∈ b₁ := (hother b₁ hb₁L3 (fun h => hc'0 (by subst h; exact hc₁.symm))
        (fun _ h => hc'a (hc₁.symm.trans h))).2
      have hw2 : w0 ∈ b₂ := (hother b₂ hb₂L3 (fun h => hc'0 (by subst h; exact hc₂.symm))
        (fun _ h => hc'a (hc₂.symm.trans h))).2
      have hdisj := disjoint_of_same_color L c3 hc3 (fun h => hne (Subtype.mk.inj h)) (hc₁.trans hc₂.symm)
      exact 𝒦.mp                    hdisj hw1 hw2
    have hSc'_le3 : (supp L c3 c').card ≤ 3 := by
      calc (supp L c3 c').card ≤ ∑ b ∈ Cc', b.card := 𝓖                     
        _ ≤ ∑ _b ∈ Cc', 3 := 𝓊                 fun b hb => by
            obtain ⟨hbL3, _, hcb⟩ := 𝒜.mp                 hb
            have := (hother b hbL3 (fun h => hc'0 (by subst h; exact hcb.symm))
              (fun _ h => hc'a (hcb.symm.trans h))).1
            omega
        _ = 3 * Cc'.card := by simp [mul_comm]
        _ ≤ 3 := by omega
    have hSc'_subW : supp L c3 c' ⊆ W := by
      intro z hz; obtain ⟨b, hb, hzb⟩ := 𝒞.mp                  hz
      obtain ⟨hbL3, _, hcb⟩ := 𝒜.mp                 hb
      exact hdisj_other b hbL3 (fun h => hc'0 (by subst h; exact hcb.symm)) hzb
    have hfeq : freeSet L c3 c' \ Bv = W \ supp L c3 c' := by
      ext z; simp only [freeSet, W, 𝒢               , 𝒪              , true_and]; tauto
    have hfc : (freeSet L c3 c' \ Bv).card = 9 - (supp L c3 c').card := by
      rw [hfeq, 𝒻                           hSc'_subW, hWcard]
    exact ⟨hSc'_le3, by omega⟩
  · -- Prove (V9 \ Bv).card ≤ 3: first w0 ∉ V9 (else L3 is 2-colorable), then every v ∈ V9 \ Bv lies in a 3-block of Cca, and Cca has ≤ 1 3-block!
    have hw0_not9 : w0 ∉ V9 L := by
      intro hw09
      have hdeg9 : deg2 L w0 = 9 := (𝒜.mp                 hw09).2
      obtain ⟨b0, hb0L3, hw0b0, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L w0)
      -- L3 is 2-colorable (color 0: {Bv} ∪ Cca; color 1: {b0})!
      refine hno3 ⟨fun A => if A.1 = Bv ∨ A.1 ∈ Cca then 0 else 1, fun A B hne hmeet heq => ?_⟩
      obtain ⟨z, hz⟩ := hmeet
      have hzA : z ∈ A.1 := (𝒬.mp                hz).1
      have hzB : z ∈ B.1 := (𝒬.mp                hz).2
      by_cases hA : A.1 = Bv ∨ A.1 ∈ Cca <;> by_cases hB : B.1 = Bv ∨ B.1 ∈ Cca
      · rcases hA with hA | hA <;> rcases hB with hB | hB
        · exact hne (Subtype.ext (hA.trans hB.symm))
        · exact (𝒢.mp                (hCca_sub B.1 hB hzB)).2 (hA ▸ hzA)
        · exact (𝒢.mp                (hCca_sub A.1 hA hzA)).2 (hB ▸ hzB)
        · exact 𝒦.mp                    (hCca_disj hA hB (fun h => hne (Subtype.ext h))) hzA hzB
      · simp only [if_pos hA, if_neg hB] at heq; exact absurd heq (by decide)
      · simp only [if_neg hA, if_pos hB] at heq; exact absurd heq (by decide)
      · push Not at hA hB
        have hA_w0 : w0 ∈ A.1 := (hother A.1 A.2 hA.1 (fun hb hc => hA.2 (𝒜.mpr                 ⟨hb, hb, hc⟩))).2
        have hB_w0 : w0 ∈ B.1 := (hother B.1 B.2 hB.1 (fun hb hc => hB.2 (𝒜.mpr                 ⟨hb, hb, hc⟩))).2
        exact hne (Subtype.ext ((huniq A.1 A.2 hA_w0).trans (huniq B.1 B.2 hB_w0).symm))
    -- Every v ∈ V9 \ Bv lies in a 3-block of Cca
    have hv_in_Cca3 : ∀ v ∈ V9 L \ Bv, ∃ b ∈ Cca.filter (fun a => a.card = 3), v ∈ b := by
      intro v hv
      obtain ⟨hv9, hvNotBv⟩ := 𝒢.mp                hv
      have hvnw : v ≠ w0 := fun h => hw0_not9 (h ▸ hv9)
      have hvW : v ∈ W := 𝒢.mpr                ⟨𝒪               _, hvNotBv⟩
      have hvSca : v ∈ supp L c3 ca := by
        by_contra hnot
        have hmem : v ∈ W \ supp L c3 ca := 𝒢.mpr                ⟨hvW, hnot⟩
        rw [← hfree_eq, hw0_eq, 𝒥                   ] at hmem
        exact hvnw hmem
      obtain ⟨b, hbCca, hvb⟩ := 𝒞.mp                  hvSca
      have hbL3 : b ∈ L3 L := (𝒜.mp                 hbCca).1
      have hdeg9 : deg2 L v = 9 := (𝒜.mp                 hv9).2
      have hbc : b.card = 3 := by
        have hsum : b.card + deg2 L v = 12 :=
          (E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v (by change 8 ≤ deg2 L v; omega)).2 b hbL3 hvb
        omega
      exact ⟨b, 𝒜.mpr                 ⟨hbCca, hbc⟩, hvb⟩
    -- Cca.filter (card = 3) has card ≤ 1 (since |Cca| = 2 and sum = 8 ≠ 6)!
    have hCca3_le1 : (Cca.filter (fun a => a.card = 3)).card ≤ 1 := by
      by_contra hgt
      have hsub : Cca.filter (fun a => a.card = 3) ⊆ Cca := 𝓍                    _ _
      have heq : Cca.filter (fun a => a.card = 3) = Cca :=
        𝒵                              hsub (by omega)
      have hsum6 : ∑ b ∈ Cca, b.card = 6 := by
        calc ∑ b ∈ Cca, b.card = ∑ _b ∈ Cca, 3 := 𝓲                rfl fun b hb => by
              rw [← heq] at hb; exact (𝒜.mp                 hb).2
          _ = 3 * Cca.card := by simp [mul_comm]
          _ = 6 := by omega
      omega
    have hsub : V9 L \ Bv ⊆ (Cca.filter (fun a => a.card = 3)).biUnion id := by
      intro v hv
      obtain ⟨b, hb, hvb⟩ := hv_in_Cca3 v hv
      exact 𝒞.mpr                  ⟨b, hb, hvb⟩
    calc (V9 L \ Bv).card ≤ ((Cca.filter (fun a => a.card = 3)).biUnion id).card := 𝒱                   hsub
      _ ≤ ∑ b ∈ Cca.filter (fun a => a.card = 3), b.card := 𝓖                     
      _ ≤ ∑ _b ∈ Cca.filter (fun a => a.card = 3), 3 :=
          𝓊                 fun b hb => by have := (𝒜.mp                 hb).2; omega
      _ = 3 * (Cca.filter (fun a => a.card = 3)).card := by simp [mul_comm]
      _ ≤ 3 := by omega

/- ### Part 3: Regime 1 Closure (Doubly-Blocked `V_9` Triple via `k = 5` Split) -/

private theorem close_regime1_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hex4 : ∃ b ∈ L, 4 ≤ b.card)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {v0 : Fin 12} (hv09 : v0 ∈ V9 L)
    {Bv : Finset (Fin 12)} (hBvL3 : Bv ∈ L3 L) (hv0Bv : v0 ∈ Bv) (hBv3 : Bv.card = 3)
    {c1 c2 : Fin 4} (hc1 : c1 ≠ c3 ⟨Bv, hBvL3⟩) (hc2 : c2 ≠ c3 ⟨Bv, hBvL3⟩) (hc12 : c1 ≠ c2)
    (hblk1 : 𝒯           \ Bv ⊆ supp L c3 c1)
    (hblk2 : 𝒯           \ Bv ⊆ supp L c3 c2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set c0 : Fin 4 := c3 ⟨Bv, hBvL3⟩
  -- Pick the 4th color c4 ∈ Fin 4 \ {c0, c1, c2}
  have hc4_ex : ∃ c4 : Fin 4, c4 ≠ c0 ∧ c4 ≠ c1 ∧ c4 ≠ c2 := by
    have hlt : ({c0, c1, c2} : Finset (Fin 4)).card < (𝒯           : Finset (Fin 4)).card := by
      have h1 : ({c0, c1, c2} : Finset (Fin 4)).card ≤ 3 :=
        (𝓩                     _ _).trans (𝓫                    ((𝓩                     _ _).trans (by simp)) _)
      simp only [𝓏               , 𝓎               ]; omega
    obtain ⟨c4, _, hc4not⟩ := 𝓶                                        hlt
    simp only [𝒩                , 𝒥                   , not_or] at hc4not
    exact ⟨c4, hc4not.1, hc4not.2.1, hc4not.2.2⟩
  obtain ⟨c4, hc40, hc41, hc42⟩ := hc4_ex
  set W : Finset (Fin 12) := 𝒯           \ Bv
  have hWcard : W.card = 9 := by
    rw [𝒻                           (𝓐                  _), 𝓏               , 𝓎               , hBv3]
  set A : Finset (Fin 12) := Bv ∩ V9 L
  have hA_pos : 1 ≤ A.card := 𝒶.mpr               ⟨v0, 𝒬.mpr                ⟨hv0Bv, hv09⟩⟩
  have hA_le2 : A.card ≤ 2 := by
    have hle3 : A.card ≤ 3 := (𝒱                   𝓋                       ).trans (by omega)
    by_contra hgt
    have heq : A = Bv := 𝒵                              𝓋                        (by omega)
    have hBv9 : Bv ⊆ V9 L := heq ▸ 𝓒                        
    exact no_blocked_of_full_v9_triple L hsize hlin hcov hex4 hw12 hno3 c3 hc3 hBvL3 hBv3 hBv9 c1 hc1 hblk1
  have hW_deg : ∀ w ∈ W, deg2 L w ≤ 7 := fun w hw =>
    (deg_le_7_of_two_supp L hsize hlin hcov c3 hc12 (hblk1 hw) (hblk2 hw)).1
  have hBv_notA_deg : ∀ u ∈ Bv \ A, deg2 L u ≤ 7 := fun u hu => by
    obtain ⟨huBv, huNotA⟩ := 𝒢.mp                hu
    have huNot9 : u ∉ V9 L := fun h => huNotA (𝒬.mpr                ⟨huBv, h⟩)
    exact deg_le_7_of_mem_triple_not_v9 L hsize hlin hcov hw12 hBvL3 hBv3 huBv huNot9
  -- W7 vertices lie ONLY in one 3-block of c1 and one 3-block of c2 (hence outside S c0 and S c4)
  set W7 : Finset (Fin 12) := W.filter (fun w => deg2 L w = 7)
  have hW7_blocks : ∀ w ∈ W7, ∃ (b1 b2 : Finset (Fin 12)) (hb1 : b1 ∈ L3 L) (hb2 : b2 ∈ L3 L),
      w ∈ b1 ∧ w ∈ b2 ∧ b1.card = 3 ∧ b2.card = 3 ∧
      c3 ⟨b1, hb1⟩ = c1 ∧ c3 ⟨b2, hb2⟩ = c2 ∧ ∀ b ∈ L3 L, w ∈ b → b = b1 ∨ b = b2 := fun w hw => by
    obtain ⟨hwW, hw7⟩ := 𝒜.mp                 hw
    exact (deg_le_7_of_two_supp L hsize hlin hcov c3 hc12 (hblk1 hwW) (hblk2 hwW)).2 hw7
  have hW7_not_S0 : ∀ w ∈ W7, w ∉ supp L c3 c0 := by
    intro w hw hmem
    obtain ⟨b1, b2, hb1, hb2, _, _, _, _, hc1', hc2', hun⟩ := hW7_blocks w hw
    obtain ⟨b, hb, hwb, hcb⟩ := (mem_supp_iff L c3 c0 w).mp hmem
    rcases hun b hb hwb with rfl | rfl
    · exact hc1 (hc1'.symm.trans hcb)
    · exact hc2 (hc2'.symm.trans hcb)
  have hW7_not_S4 : ∀ w ∈ W7, w ∉ supp L c3 c4 := by
    intro w hw hmem
    obtain ⟨b1, b2, hb1, hb2, _, _, _, _, hc1', hc2', hun⟩ := hW7_blocks w hw
    obtain ⟨b, hb, hwb, hcb⟩ := (mem_supp_iff L c3 c4 w).mp hmem
    rcases hun b hb hwb with rfl | rfl
    · exact hc41 (hcb.symm.trans hc1')
    · exact hc42 (hcb.symm.trans hc2')
  -- Step 1: Maximal matching N_c0 on W7
  have h2L2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (𝒜.mp                 he).2
  obtain ⟨Nc0, hNc0_L2, hNc0_W7, hNc0_disj, hNc0_max⟩ :=
    E19H3R1Analytic.exists_maximal_matching (L2 L) h2L2 W7.card W7 rfl
  set R0 : Finset (Fin 12) := W7 \ Nc0.biUnion id
  have hR0_le3 : R0.card ≤ 3 := by
    by_cases hle1 : R0.card ≤ 1
    · omega
    · obtain ⟨x, hxR0⟩ := 𝒶.mp               (by omega : 0 < R0.card)
      obtain ⟨y, hy'⟩ := 𝒶.mp               (by have := 𝒲                         hxR0; omega : 0 < (R0.erase x).card)
      have hyR0 : y ∈ R0 := 𝒰                       hy'
      have hxy : x ≠ y := (𝒷                      hy').symm
      have hxW7 : x ∈ W7 := (𝒢.mp                hxR0).1
      have hyW7 : y ∈ W7 := (𝒢.mp                hyR0).1
      obtain ⟨bx1, bx2, hbx1, hbx2, hxb1, hxb2, hbx1c, hbx2c, hcx1, hcx2, hux⟩ := hW7_blocks x hxW7
      obtain ⟨by1, by2, hby1, hby2, hyb1, hyb2, _, _, hcy1, hcy2, huy⟩ := hW7_blocks y hyW7
      have hxy_notL2 : ({x, y} : Finset (Fin 12)) ∉ L2 L := fun hmem =>
        hNc0_max {x, y} hmem (by
          intro z hz; simp only [𝒩                , 𝒥                   ] at hz
          rcases hz with rfl | rfl <;> assumption)
      obtain ⟨Bxy, hBxyL, hxBxy, hyBxy⟩ := hcov x y hxy
      have hBxyL3 : Bxy ∈ L3 L := by
        refine 𝒜.mpr                 ⟨hBxyL, ?_⟩
        have h2 := hsize Bxy hBxyL
        by_contra hlt
        have h2eq : Bxy.card = 2 := by omega
        have hsub : ({x, y} : Finset (Fin 12)) ⊆ Bxy := by
          intro z hz; simp only [𝒩                , 𝒥                   ] at hz
          rcases hz with rfl | rfl <;> assumption
        have heq : ({x, y} : Finset (Fin 12)) = Bxy :=
          𝒵                              hsub (by rw [𝓀                hxy, h2eq])
        exact hxy_notL2 (heq ▸ 𝒜.mpr                 ⟨hBxyL, h2eq⟩)
      have hBxy_c : Bxy = bx1 ∨ Bxy = bx2 := hux Bxy hBxyL3 hxBxy
      have hBxy3 : Bxy.card = 3 := by rcases hBxy_c with rfl | rfl <;> assumption
      -- Every z ∈ R0 lies in Bxy!
      have hR0_sub : R0 ⊆ Bxy := by
        intro z hzR0
        by_cases hzx : z = x
        · exact hzx ▸ hxBxy
        by_cases hzy : z = y
        · exact hzy ▸ hyBxy
        by_contra hzNot
        have hzW7 : z ∈ W7 := (𝒢.mp                hzR0).1
        -- {x, z} ∉ L2 and {y, z} ∉ L2
        have hxz_not : ({x, z} : Finset (Fin 12)) ∉ L2 L := fun hmem =>
          hNc0_max {x, z} hmem (by
            intro u hu; simp only [𝒩                , 𝒥                   ] at hu
            rcases hu with rfl | rfl <;> assumption)
        have hyz_not : ({y, z} : Finset (Fin 12)) ∉ L2 L := fun hmem =>
          hNc0_max {y, z} hmem (by
            intro u hu; simp only [𝒩                , 𝒥                   ] at hu
            rcases hu with rfl | rfl <;> assumption)
        obtain ⟨Bxz, hBxzL, hxBxz, hzBxz⟩ := hcov x z (Ne.symm hzx)
        have hBxzL3 : Bxz ∈ L3 L := by
          refine 𝒜.mpr                 ⟨hBxzL, ?_⟩
          have h2 := hsize Bxz hBxzL
          by_contra hlt
          have h2eq : Bxz.card = 2 := by omega
          have heq : ({x, z} : Finset (Fin 12)) = Bxz :=
            𝒵                              (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
              (by rw [𝓀                (Ne.symm hzx), h2eq])
          exact hxz_not (heq ▸ 𝒜.mpr                 ⟨hBxzL, h2eq⟩)
        obtain ⟨Byz, hByzL, hyByz, hzByz⟩ := hcov y z (Ne.symm hzy)
        have hByzL3 : Byz ∈ L3 L := by
          refine 𝒜.mpr                 ⟨hByzL, ?_⟩
          have h2 := hsize Byz hByzL
          by_contra hlt
          have h2eq : Byz.card = 2 := by omega
          have heq : ({y, z} : Finset (Fin 12)) = Byz :=
            𝒵                              (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
              (by rw [𝓀                (Ne.symm hzy), h2eq])
          exact hyz_not (heq ▸ 𝒜.mpr                 ⟨hByzL, h2eq⟩)
        have hBxz_ne : Bxz ≠ Bxy := fun h => hzNot (h ▸ hzBxz)
        have hByz_ne : Byz ≠ Bxy := fun h => hzNot (h ▸ hzByz)
        -- Both Bxz and Byz have the OTHER color from Bxy, and both contain z, so Bxz = Byz!
        have hcol_eq : c3 ⟨Bxz, hBxzL3⟩ = c3 ⟨Byz, hByzL3⟩ := by
          rcases hBxy_c with hBxy_eq | hBxy_eq
          · have hBxz_eq : Bxz = bx2 := by
              rcases hux Bxz hBxzL3 hxBxz with h | h
              · exact (hBxz_ne (h.trans hBxy_eq.symm)).elim
              · exact h
            have hBy_eq : Bxy = by1 := by
              rcases huy Bxy hBxyL3 hyBxy with h | h
              · exact h
              · exfalso; exact hc12 (hcx1.symm.trans (by
                  have heq : (⟨bx1, hbx1⟩ : ↑(L3 L)) = ⟨by2, hby2⟩ := Subtype.ext (hBxy_eq.symm.trans h)
                  rw [heq]; exact hcy2))
            have hByz_eq : Byz = by2 := by
              rcases huy Byz hByzL3 hyByz with h | h
              · exact (hByz_ne (h.trans hBy_eq.symm)).elim
              · exact h
            subst hBxz_eq; subst hByz_eq; exact hcx2.trans hcy2.symm
          · have hBxz_eq : Bxz = bx1 := by
              rcases hux Bxz hBxzL3 hxBxz with h | h
              · exact h
              · exact (hBxz_ne (h.trans hBxy_eq.symm)).elim
            have hBy_eq : Bxy = by2 := by
              rcases huy Bxy hBxyL3 hyBxy with h | h
              · exfalso; exact hc12 (by
                  calc c1 = c3 ⟨by1, hby1⟩ := hcy1.symm
                    _ = c3 ⟨bx2, hbx2⟩ := congrArg c3 (Subtype.ext (h.symm.trans hBxy_eq))
                    _ = c2 := hcx2)
              · exact h
            have hByz_eq : Byz = by1 := by
              rcases huy Byz hByzL3 hyByz with h | h
              · exact h
              · exact (hByz_ne (h.trans hBy_eq.symm)).elim
            subst hBxz_eq; subst hByz_eq; exact hcx1.trans hcy1.symm
        have hsame : Bxz = Byz := by
          by_contra hne_b
          have hd := disjoint_of_same_color L c3 hc3 (fun h => hne_b (Subtype.mk.inj h)) hcol_eq
          exact 𝒦.mp                    hd hzBxz hzByz
        -- Now {x, y} ⊆ Bxy ∩ Bxz, contradicting hlin!
        have hsub2 : ({x, y} : Finset (Fin 12)) ⊆ Bxy ∩ Bxz := by
          intro u hu; simp only [𝒩                , 𝒥                   ] at hu
          rcases hu with rfl | rfl
          · exact 𝒬.mpr                ⟨hxBxy, hxBxz⟩
          · exact 𝒬.mpr                ⟨hyBxy, hsame ▸ hyByz⟩
        have hle1' := hlin Bxy hBxyL Bxz hBxzL hBxz_ne.symm
        have h2' : 2 ≤ (Bxy ∩ Bxz).card := by
          have := 𝒱                   hsub2; rw [𝓀                hxy] at this; exact this
        omega
      exact (𝒱                   hR0_sub).trans (by omega)
  -- Step 2: Pick a block B1 ∈ C_{c1} and split C_{c1} into {B1} (color 4) and C_{c1} \ {B1} (color c1)
  have hW_ne : W.Nonempty := 𝒶.mp               (by omega)
  obtain ⟨w_any, hw_any⟩ := hW_ne
  obtain ⟨B1, hB1L3, _, hB1c⟩ := (mem_supp_iff L c3 c1 w_any).mp (hblk1 hw_any)
  have hB1L : B1 ∈ L := (𝒜.mp                 hB1L3).1
  have hB1ne : B1 ≠ Bv := fun h => hc1 (by subst h; exact hB1c.symm)
  have hB1_3 : 3 ≤ B1.card := (𝒜.mp                 hB1L3).2
  have hB1_5 : B1.card ≤ 5 := hle5 B1 hB1L
  have hWB1_ge2 : 2 ≤ (W ∩ B1).card := by
    have hle1 := hlin B1 hB1L Bv (𝒜.mp                 hBvL3).1 hB1ne
    have hsplit : B1 = (W ∩ B1) ∪ (B1 ∩ Bv) := by
      ext z; simp only [W, 𝓃               , 𝒬               , 𝒢               , 𝒪              , true_and]
      by_cases hz : z ∈ Bv <;> tauto
    have hcu := 𝓣                    (W ∩ B1) (B1 ∩ Bv)
    rw [← hsplit] at hcu
    omega
  have hW_sdiff_B1_ge4 : 4 ≤ (W \ B1).card := by
    have h1 : (W ∩ B1).card ≤ 5 := (𝒱                   𝓒                        ).trans hB1_5
    have hsd : W \ B1 = W \ (W ∩ B1) := by ext z; simp only [𝒢               , 𝒬               ]; tauto
    have h2 : (W \ (W ∩ B1)).card = W.card - (W ∩ B1).card := 𝒻                           𝓋                       
    have h3 : (W ∩ B1).card ≤ W.card := 𝒱                   𝓋                       
    rw [hsd, h2]; omega
  -- Every a ∈ A is adjacent in L2 to every w ∈ W
  have hAW_L2 : ∀ a ∈ A, ∀ w ∈ W, ({a, w} : Finset (Fin 12)) ∈ L2 L := fun a ha w hw =>
    pair_mem_L2_of_v9_not_mem L hsize hlin hcov hw12 (𝒬.mp                ha).2 hBvL3
      (𝒬.mp                ha).1 (𝒢.mp                hw).2
  -- Build Nc1 (matching A into W ∩ B1, prioritizing R0 ∩ B1) and N4 (matching A into W \ B1, prioritizing R0 \ B1)
  have hA_disj_WB1 : Disjoint A (W ∩ B1) := by
    rw [𝒦                   ]; intro z hzA hzW
    exact (𝒢.mp                (𝒬.mp                hzW).1).2 (𝒬.mp                hzA).1
  have hA_disj_WsB1 : Disjoint A (W \ B1) := by
    rw [𝒦                   ]; intro z hzA hzW
    exact (𝒢.mp                (𝒢.mp                hzW).1).2 (𝒬.mp                hzA).1
  obtain ⟨Nc1, hNc1_L2, hNc1_ep, hNc1_disj, hNc1_cov, hNc1_pri⟩ :=
    bipartite_matching_prioritize (L2 L) A.card A (W ∩ B1) (R0 ∩ B1) rfl hA_disj_WB1
      (𝓴                               (fun z hz => (𝒜.mp                 (𝒢.mp                hz).1).1))
      (by omega) (fun a ha b hb => hAW_L2 a ha b (𝒬.mp                hb).1)
  obtain ⟨N4, hN4_L2, hN4_ep, hN4_disj, hN4_cov, hN4_pri⟩ :=
    bipartite_matching_prioritize (L2 L) A.card A (W \ B1) (R0 \ B1) rfl hA_disj_WsB1
      (𝓧                         (fun z hz => (𝒜.mp                 (𝒢.mp                hz).1).1) (Subset.refl _))
      (by omega) (fun a ha b hb => hAW_L2 a ha b (𝒢.mp                hb).1)
  -- R1 := R0 \ (Nc1.biUnion id ∪ N4.biUnion id) has card ≤ 2
  set R1 : Finset (Fin 12) := R0 \ (Nc1.biUnion id ∪ N4.biUnion id)
  have hR1_le2 : R1.card ≤ 2 := by
    by_cases hR0ne : R0.Nonempty
    · obtain ⟨r, hrR0⟩ := hR0ne
      have hex_hit : ∃ p ∈ R0, p ∈ Nc1.biUnion id ∪ N4.biUnion id := by
        by_cases hrB1 : r ∈ B1
        · obtain ⟨p, hp, hpm⟩ := hNc1_pri (𝒶.mp               (by omega)) ⟨r, 𝒬.mpr                ⟨hrR0, hrB1⟩⟩
          exact ⟨p, (𝒬.mp                hp).1, 𝓑                     _ hpm⟩
        · obtain ⟨p, hp, hpm⟩ := hN4_pri (𝒶.mp               (by omega)) ⟨r, 𝒢.mpr                ⟨hrR0, hrB1⟩⟩
          exact ⟨p, (𝒢.mp                hp).1, 𝓉                      _ hpm⟩
      obtain ⟨p, hpR0, hphit⟩ := hex_hit
      have hsub : R1 ⊆ R0.erase p := fun z hz => by
        obtain ⟨hzR0, hznot⟩ := 𝒢.mp                hz
        exact 𝒿.mpr                ⟨fun h => hznot (h ▸ hphit), hzR0⟩
      have := 𝒲                         hpR0
      have := 𝒱                   hsub
      omega
    · rw [𝓛                               ] at hR0ne
      simp [R1, hR0ne]
  -- Step 3: Build Nc4 matching A and R1 (covering all of R1 if |R1| ≤ |A|, else covering all of A and 1 of R1)
  have hA_disj_R1 : Disjoint A R1 := by
    rw [𝒦                   ]; intro z hzA hzR1
    have hzW : z ∈ W := (𝒜.mp                 (𝒢.mp                (𝒢.mp                hzR1).1).1).1
    exact (𝒢.mp                hzW).2 (𝒬.mp                hzA).1
  obtain ⟨Nc4, hNc4_L2, hNc4_ep, hNc4_disj, hNc4_case⟩ :
      ∃ Nc4 : Finset (Finset (Fin 12)),
        Nc4 ⊆ L2 L ∧
        (∀ e ∈ Nc4, ∃ a ∈ A, ∃ r ∈ R1, e = {a, r}) ∧
        (∀ e₁ ∈ Nc4, ∀ e₂ ∈ Nc4, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (R1 ⊆ Nc4.biUnion id ∨
          (A ⊆ Nc4.biUnion id ∧ ∃ rstar ∈ R1, R1 \ Nc4.biUnion id ⊆ {rstar})) := by
    by_cases hle : R1.card ≤ A.card
    · obtain ⟨M, hME, hMep, hMdisj, hMcov, _⟩ :=
        bipartite_matching_prioritize (L2 L) R1.card R1 A ∅ rfl hA_disj_R1.symm
          (𝓇                   _) hle (fun r hr a ha => by
            rw [𝓆               ]
            exact hAW_L2 a ha r (𝒜.mp                 (𝒢.mp                (𝒢.mp                hr).1).1).1)
      refine ⟨M, hME, fun e he => ?_, hMdisj, Or.inl hMcov⟩
      obtain ⟨r, hr, a, ha, rfl⟩ := hMep e he
      exact ⟨a, ha, r, hr, 𝓆                r a⟩
    · -- A.card < R1.card ≤ 2, so A.card = 1 and R1.card = 2
      have hA1 : A.card = 1 := by omega
      have hR12 : R1.card = 2 := by omega
      obtain ⟨M, hME, hMep, hMdisj, hMcov, hMpri⟩ :=
        bipartite_matching_prioritize (L2 L) A.card A R1 R1 rfl hA_disj_R1
          (Subset.refl _) (by omega) (fun a ha r hr =>
            hAW_L2 a ha r (𝒜.mp                 (𝒢.mp                (𝒢.mp                hr).1).1).1)
      obtain ⟨p, hpR1, hpm⟩ := hMpri (𝒶.mp               (by omega)) (𝒶.mp               (by omega))
      have her1 : (R1.erase p).card = 1 := by have := 𝒲                         hpR1; omega
      obtain ⟨rstar, hrstar_eq⟩ := 𝓂.mp                  her1
      have hrstar_mem : rstar ∈ R1 := by
        have : rstar ∈ R1.erase p := by rw [hrstar_eq]; exact 𝒸                         _
        exact 𝒰                       this
      refine ⟨M, hME, hMep, hMdisj, Or.inr ⟨hMcov, rstar, hrstar_mem, fun z hz => ?_⟩⟩
      obtain ⟨hzR1, hznot⟩ := 𝒢.mp                hz
      have hzp : z ≠ p := fun h => hznot (h ▸ hpm)
      have : z ∈ R1.erase p := 𝒿.mpr                ⟨hzp, hzR1⟩
      rw [hrstar_eq] at this; exact this
  -- Define 5-coloring c5 and 5 matchings N5
  let c5 : ↑(L3 L) → Fin 5 := fun X =>
    if X.1 = B1 then ⟨4, by omega⟩ else ⟨(c3 X).1, by have := (c3 X).2; omega⟩
  have hc5 : ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c5 X ≠ c5 Y := by
    intro X Y hne hmeet heq
    have hval := congrArg Fin.val heq
    dsimp only [c5] at hval
    by_cases hX : X.1 = B1 <;> by_cases hY : Y.1 = B1
    · exact hne (Subtype.ext (hX.trans hY.symm))
    · simp only [if_pos hX, if_neg hY] at hval; have := (c3 Y).2; omega
    · simp only [if_neg hX, if_pos hY] at hval; have := (c3 X).2; omega
    · simp only [if_neg hX, if_neg hY] at hval
      exact hc3 X Y hne hmeet (Fin.ext hval)
  let f0 : Fin 5 := ⟨c0.1, by have := c0.2; omega⟩
  let f1 : Fin 5 := ⟨c1.1, by have := c1.2; omega⟩
  let f4 : Fin 5 := ⟨c4.1, by have := c4.2; omega⟩
  let f5 : Fin 5 := ⟨4, by omega⟩
  have hf_ne01 : f0 ≠ f1 := fun h => hc1 (Fin.ext (by have := congrArg Fin.val h; dsimp [f0, f1] at this; exact this.symm))
  have hf_ne04 : f0 ≠ f4 := fun h => hc40 (Fin.ext (by have := congrArg Fin.val h; dsimp [f0, f4] at this; exact this.symm))
  have hf_ne14 : f1 ≠ f4 := fun h => hc41 (Fin.ext (by have := congrArg Fin.val h; dsimp [f1, f4] at this; exact this.symm))
  have hf_ne05 : f0 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f0, f5] at this; have := c0.2; omega
  have hf_ne15 : f1 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f1, f5] at this; have := c1.2; omega
  have hf_ne45 : f4 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f4, f5] at this; have := c4.2; omega
  let N5 : Fin 5 → Finset (Finset (Fin 12)) := fun i =>
    if i = f0 then Nc0 else if i = f1 then Nc1 else if i = f4 then Nc4 else if i = f5 then N4 else ∅
  -- Pairwise edge-disjointness of Nc0, Nc1, Nc4, N4
  have hdisj_c1_4 : Disjoint Nc1 N4 := by
    rw [𝒦                   ]; intro e he1 he4
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hNc1_ep e he1
    obtain ⟨a4, ha4, b4, hb4, heq⟩ := hN4_ep {a1, b1} he4
    have hb1_in : b1 ∈ ({a4, b4} : Finset (Fin 12)) := heq ▸ by simp
    simp only [𝒩                , 𝒥                   ] at hb1_in
    rcases hb1_in with rfl | rfl
    · exact 𝒦.mp                    hA_disj_WB1 ha4 hb1
    · exact (𝒢.mp                hb4).2 (𝒬.mp                hb1).2
  have hdisj_c1_c4 : Disjoint Nc1 Nc4 := by
    rw [𝒦                   ]; intro e he1 he4
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hNc1_ep e he1
    obtain ⟨a4, ha4, r4, hr4, heq⟩ := hNc4_ep {a1, b1} he4
    have hr4_in : r4 ∈ ({a1, b1} : Finset (Fin 12)) := heq.symm ▸ by simp
    simp only [𝒩                , 𝒥                   ] at hr4_in
    rcases hr4_in with rfl | rfl
    · exact 𝒦.mp                    hA_disj_R1 ha1 hr4
    · exact (𝒢.mp                hr4).2 (𝓑                     _ (𝒞.mpr                  ⟨{a1, r4}, he1, by simp⟩))
  have hdisj_4_c4 : Disjoint N4 Nc4 := by
    rw [𝒦                   ]; intro e he4 hec4
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hN4_ep e he4
    obtain ⟨a4, ha4, r4, hr4, heq⟩ := hNc4_ep {a1, b1} hec4
    have hr4_in : r4 ∈ ({a1, b1} : Finset (Fin 12)) := heq.symm ▸ by simp
    simp only [𝒩                , 𝒥                   ] at hr4_in
    rcases hr4_in with rfl | rfl
    · exact 𝒦.mp                    hA_disj_R1 ha1 hr4
    · exact (𝒢.mp                hr4).2 (𝓉                      _ (𝒞.mpr                  ⟨{a1, r4}, he4, by simp⟩))
  -- Helper: subtracting a set of ≥ k edges from deg2 L v
  have hsub_deg : ∀ (v : Fin 12) (K : Finset (Finset (Fin 12))),
      K ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) → K ⊆ 𝒯.biUnion           N5 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card + K.card ≤ deg2 L v := by
    intro v K hKL hKU
    have hdisjK : Disjoint ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5) K := by
      rw [𝒦                   ]; intro e he1 he2
      exact (𝒢.mp                he1).2 (hKU he2)
    have hsubU : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5) ∪ K ⊆
        L.filter (fun e => e.card = 2 ∧ v ∈ e) := 𝓥                   𝓈                   hKL
    have := 𝒱                   hsubU
    rw [𝓹                             hdisjK] at this
    exact this
  have hmem_U5 : ∀ i e, e ∈ N5 i → e ∈ 𝒯.biUnion           N5 := fun i e he =>
    𝒞.mpr                  ⟨i, 𝒪               _, he⟩
  have hA_hit2 : ∀ a ∈ A, ((L.filter fun e => e.card = 2 ∧ a ∈ e) \ 𝒯.biUnion           N5).card ≤ 7 := by
    intro a ha
    obtain ⟨e1, he1, hae1⟩ := 𝒞.mp                  (hNc1_cov ha)
    obtain ⟨e4, he4, hae4⟩ := 𝒞.mp                  (hN4_cov ha)
    have hne14 : e1 ≠ e4 := fun h => 𝒦.mp                    hdisj_c1_4 he1 (h ▸ he4)
    have hK_subL : ({e1, e4} : Finset (Finset (Fin 12))) ⊆ L.filter (fun e => e.card = 2 ∧ a ∈ e) := by
      intro e he; simp only [𝒩                , 𝒥                   ] at he
      rcases he with rfl | rfl
      · have h2 := 𝒜.mp                 (hNc1_L2 he1); exact 𝒜.mpr                 ⟨h2.1, h2.2, hae1⟩
      · have h2 := 𝒜.mp                 (hN4_L2 he4); exact 𝒜.mpr                 ⟨h2.1, h2.2, hae4⟩
    have hK_subU : ({e1, e4} : Finset (Finset (Fin 12))) ⊆ 𝒯.biUnion           N5 := by
      intro e he; simp only [𝒩                , 𝒥                   ] at he
      rcases he with rfl | rfl
      · exact hmem_U5 f1 e (by simp only [N5, hf_ne01.symm, ite_false, ite_true]; exact he1)
      · exact hmem_U5 f5 e (by simp only [N5, hf_ne05.symm, hf_ne15.symm, hf_ne45.symm, ite_false, ite_true]; exact he4)
    have hle := hsub_deg a {e1, e4} hK_subL hK_subU
    rw [𝓀                hne14] at hle
    have ha9 : deg2 L a = 9 := (𝒜.mp                 (𝒬.mp                ha).2).2
    omega
  have hW_hit1 : ∀ w ∈ W, (w ∈ Nc0.biUnion id ∨ w ∈ Nc1.biUnion id ∨ w ∈ N4.biUnion id ∨ w ∈ Nc4.biUnion id) →
      ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ 𝒯.biUnion           N5).card ≤ 6 := by
    intro w hw hhit
    obtain ⟨e, heL2, hwe, heU⟩ : ∃ e ∈ L2 L, w ∈ e ∧ e ∈ 𝒯.biUnion           N5 := by
      rcases hhit with h | h | h | h
      · obtain ⟨e, he, hwe⟩ := 𝒞.mp                  h
        exact ⟨e, hNc0_L2 he, hwe, hmem_U5 f0 e (by simp only [N5, ite_true]; exact he)⟩
      · obtain ⟨e, he, hwe⟩ := 𝒞.mp                  h
        exact ⟨e, hNc1_L2 he, hwe, hmem_U5 f1 e (by simp only [N5, hf_ne01.symm, ite_false, ite_true]; exact he)⟩
      · obtain ⟨e, he, hwe⟩ := 𝒞.mp                  h
        exact ⟨e, hN4_L2 he, hwe, hmem_U5 f5 e (by simp only [N5, hf_ne05.symm, hf_ne15.symm, hf_ne45.symm, ite_false, ite_true]; exact he)⟩
      · obtain ⟨e, he, hwe⟩ := 𝒞.mp                  h
        exact ⟨e, hNc4_L2 he, hwe, hmem_U5 f4 e (by simp only [N5, hf_ne04.symm, hf_ne14.symm, ite_false, ite_true]; exact he)⟩
    have hle := hsub_deg w {e}
      (𝒾.mpr                           (𝒜.mpr                 ⟨(𝒜.mp                 heL2).1, (𝒜.mp                 heL2).2, hwe⟩))
      (𝒾.mpr                           heU)
    rw [𝓁                    ] at hle
    have hw7 := hW_deg w hw
    omega
  -- Apply color_of_match_absorb_fournier_12 with k = 5!
  refine E19H3R1Analytic.color_of_match_absorb_fournier_12 L hsize 5 (by omega) c5 N5 hc5 ?_ ?_ ?_ ?_
  · intro i; dsimp only [N5]
    split_ifs
    · exact hNc0_disj
    · exact hNc1_disj
    · exact hNc4_disj
    · exact hN4_disj
    · intro _ h; exact (𝒳                   _ h).elim
  · intro X e he
    dsimp only [N5] at he
    split_ifs at he with h0 h1 h4 h5
    · -- c5 X = f0: X ≠ B1 and c3 X = c0
      have hX_c0 : c3 X = c0 := by
        have hv := congrArg Fin.val h0; dsimp only [c5, f0] at hv
        split_ifs at hv with hXB
        · simp only at hv; have := c0.2; omega
        · exact Fin.ext hv
      rw [𝒦                   ]; intro z hzX hze
      exact hW7_not_S0 z (hNc0_W7 e he hze) ((mem_supp_iff L c3 c0 z).mpr ⟨X.1, X.2, hzX, hX_c0⟩)
    · -- c5 X = f1: X ≠ B1 and c3 X = c1
      have hX_neB1 : X.1 ≠ B1 := by
        intro hXB; have hv := congrArg Fin.val h1; dsimp only [c5, f1] at hv
        rw [if_pos hXB] at hv; simp only at hv; have := c1.2; omega
      have hX_c1 : c3 X = c1 := by
        have hv := congrArg Fin.val h1; dsimp only [c5, f1] at hv
        rw [if_neg hX_neB1] at hv; exact Fin.ext hv
      obtain ⟨a, haA, b, hbWB1, rfl⟩ := hNc1_ep e he
      rw [𝒦                   ]; intro z hzX hze
      simp only [𝒩                , 𝒥                   ] at hze
      rcases hze with rfl | rfl
      · have ha9 : deg2 L z = 9 := (𝒜.mp                 (𝒬.mp                haA).2).2
        obtain ⟨b0, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L z)
        have hXeq : X.1 = Bv := (huniq X.1 X.2 hzX).trans (huniq Bv hBvL3 (𝒬.mp                haA).1).symm
        exact hc1 (hX_c1.symm.trans (by have : X = ⟨Bv, hBvL3⟩ := Subtype.ext hXeq; rw [this]))
      · have hdisj := disjoint_of_same_color L c3 hc3 (fun h => hX_neB1 (congrArg Subtype.val h)) (hX_c1.trans hB1c.symm)
        exact 𝒦.mp                    hdisj hzX (𝒬.mp                hbWB1).2
    · -- c5 X = f4: X ≠ B1 and c3 X = c4
      have hX_c4 : c3 X = c4 := by
        have hv := congrArg Fin.val h4; dsimp only [c5, f4] at hv
        split_ifs at hv with hXB
        · simp only at hv; have := c4.2; omega
        · exact Fin.ext hv
      obtain ⟨a, haA, r, hrR1, rfl⟩ := hNc4_ep e he
      rw [𝒦                   ]; intro z hzX hze
      simp only [𝒩                , 𝒥                   ] at hze
      rcases hze with rfl | rfl
      · have ha9 : deg2 L z = 9 := (𝒜.mp                 (𝒬.mp                haA).2).2
        obtain ⟨b0, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L z)
        have hXeq : X.1 = Bv := (huniq X.1 X.2 hzX).trans (huniq Bv hBvL3 (𝒬.mp                haA).1).symm
        exact hc40 (hX_c4.symm.trans (by have : X = ⟨Bv, hBvL3⟩ := Subtype.ext hXeq; rw [this]))
      · have hrW7 : z ∈ W7 := (𝒢.mp                (𝒢.mp                hrR1).1).1
        exact hW7_not_S4 z hrW7 ((mem_supp_iff L c3 c4 z).mpr ⟨X.1, X.2, hzX, hX_c4⟩)
    · -- c5 X = f5: X = B1
      have hX_eqB1 : X.1 = B1 := by
        by_contra hneB1
        have hv := congrArg Fin.val h5; dsimp only [c5, f5] at hv
        rw [if_neg hneB1] at hv; simp only at hv; have := (c3 X).2; omega
      obtain ⟨a, haA, b, hbWsB1, rfl⟩ := hN4_ep e he
      rw [𝒦                   ]; intro z hzX hze
      rw [hX_eqB1] at hzX
      simp only [𝒩                , 𝒥                   ] at hze
      rcases hze with rfl | rfl
      · have ha9 : deg2 L z = 9 := (𝒜.mp                 (𝒬.mp                haA).2).2
        obtain ⟨b0, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L z)
        exact hB1ne ((huniq B1 hB1L3 hzX).trans (huniq Bv hBvL3 (𝒬.mp                haA).1).symm)
      · exact (𝒢.mp                hbWsB1).2 hzX
    · exact (𝒳                   _ he).elim
  · intro v
    by_cases hvBv : v ∈ Bv
    · by_cases hvA : v ∈ A
      · have := hA_hit2 v hvA; omega
      · have hle := 𝒱                   (𝓈                   (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := 𝒯.biUnion           N5))
        change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card ≤ deg2 L v at hle
        have := hBv_notA_deg v (𝒢.mpr                ⟨hvBv, hvA⟩)
        omega
    · have hle := 𝒱                   (𝓈                   (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := 𝒯.biUnion           N5))
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card ≤ deg2 L v at hle
      have := hW_deg v (𝒢.mpr                ⟨𝒪               _, hvBv⟩)
      omega
  · -- Acyclicity of tight set {v : 5 + deg_rem(v) = 12} (i.e. deg_rem(v) = 7)
    have hno_Bv : ∀ e ∈ (L2 L) \ 𝒯.biUnion           N5, ¬ (e ⊆ Bv) := by
      intro e he hsub
      have heL2 := (𝒢.mp                he).1
      have heL := (𝒜.mp                 heL2).1
      have he2 := (𝒜.mp                 heL2).2
      have hne : e ≠ Bv := fun h => by subst h; omega
      have hle1 := hlin e heL Bv (𝒜.mp                 hBvL3).1 hne
      rw [𝓵.mpr                    hsub] at hle1
      omega
    rcases hNc4_case with hR1_all | ⟨hA_all, rstar, _, hR1_sub⟩
    · -- Tight set ⊆ Bv (independent set!)
      intro B hB hBne
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      have hB_Bv : B ⊆ Bv := fun v hv => by
        have hv7 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card = 7 := by
          have := (𝒜.mp                 (hB hv)).2; omega
        by_contra hvNotBv
        have hvW : v ∈ W := 𝒢.mpr                ⟨𝒪               _, hvNotBv⟩
        have hle := 𝒱                   (𝓈                   (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := 𝒯.biUnion           N5))
        change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card ≤ deg2 L v at hle
        have hdeg7 : deg2 L v = 7 := by have := hW_deg v hvW; omega
        have hvW7 : v ∈ W7 := 𝒜.mpr                 ⟨hvW, hdeg7⟩
        by_cases h0 : v ∈ Nc0.biUnion id
        · have := hW_hit1 v hvW (Or.inl h0); omega
        by_cases h1 : v ∈ Nc1.biUnion id
        · have := hW_hit1 v hvW (Or.inr (Or.inl h1)); omega
        by_cases h4 : v ∈ N4.biUnion id
        · have := hW_hit1 v hvW (Or.inr (Or.inr (Or.inl h4))); omega
        have hvR1 : v ∈ R1 := 𝒢.mpr                ⟨𝒢.mpr                ⟨hvW7, h0⟩, by simp [h1, h4]⟩
        have := hW_hit1 v hvW (Or.inr (Or.inr (Or.inr (hR1_all hvR1))))
        omega
      have hemp : (((L2 L) \ 𝒯.biUnion           N5).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
        ext e; simp only [𝒜                , 𝒳                  , iff_false]
        rintro ⟨he, _, heB⟩; exact hno_Bv e he (heB.trans hB_Bv)
      rw [hemp, 𝓙                ]; omega
    · -- Tight set ⊆ insert rstar Bv (independent set Bv + single vertex rstar → forest!)
      intro B hB hBne
      refine forest_of_indep_union_opt ((L2 L) \ 𝒯.biUnion           N5)
        (fun e he => (𝒜.mp                 (𝒢.mp                he).1).2) Bv hno_Bv rstar B (hB.trans ?_) hBne
      intro v hv
      have hv7 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card = 7 := by
        have := (𝒜.mp                 hv).2; omega
      by_cases hvBv : v ∈ Bv
      · exact 𝓔                        hvBv
      · have hvW : v ∈ W := 𝒢.mpr                ⟨𝒪               _, hvBv⟩
        have hle := 𝒱                   (𝓈                   (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := 𝒯.biUnion           N5))
        change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N5).card ≤ deg2 L v at hle
        have hdeg7 : deg2 L v = 7 := by have := hW_deg v hvW; omega
        have hvW7 : v ∈ W7 := 𝒜.mpr                 ⟨hvW, hdeg7⟩
        by_cases h0 : v ∈ Nc0.biUnion id
        · have := hW_hit1 v hvW (Or.inl h0); omega
        by_cases h1 : v ∈ Nc1.biUnion id
        · have := hW_hit1 v hvW (Or.inr (Or.inl h1)); omega
        by_cases h4 : v ∈ N4.biUnion id
        · have := hW_hit1 v hvW (Or.inr (Or.inr (Or.inl h4))); omega
        by_cases hc4' : v ∈ Nc4.biUnion id
        · have := hW_hit1 v hvW (Or.inr (Or.inr (Or.inr hc4'))); omega
        have hvR1 : v ∈ R1 := 𝒢.mpr                ⟨𝒢.mpr                ⟨hvW7, h0⟩, by simp [h1, h4]⟩
        have hvr : v ∈ ({rstar} : Finset (Fin 12)) := hR1_sub (𝒢.mpr                ⟨hvR1, hc4'⟩)
        rw [𝒥                   ] at hvr
        exact hvr ▸ 𝓚                      _ _

/- ### Part 4: Minimum-Tight-Set Acyclicity Theorem for `k = 4` -/

private abbrev remEdges (L : Finset (Finset (Fin 12)))
    (N : Fin 4 → Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L2 L \ 𝒯.biUnion           N

private abbrev remDeg (L : Finset (Finset (Fin 12)))
    (N : Fin 4 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N).card

private abbrev tightSet (L : Finset (Finset (Fin 12)))
    (N : Fin 4 → Finset (Finset (Fin 12))) : Finset (Fin 12) :=
  𝒯.filter           fun v : Fin 12 => remDeg L N v = 8

private abbrev hits (N : Fin 4 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (𝒯.filter           fun c : Fin 4 => v ∈ (N c).biUnion id).card

private def Valid4Match (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin 4) (N : Fin 4 → Finset (Finset (Fin 12))) : Prop :=
  (∀ c, N c ⊆ L2 L) ∧
  (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
  (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
  (∀ v : Fin 12, remDeg L N v ≤ 8)

private lemma remDeg_add_hits (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N) (v : Fin 12) :
    remDeg L N v + hits N v = deg2 L v := by
  obtain ⟨hNL2, _, hNmatch, hNpair, _⟩ := hN
  set E_v := L.filter (fun e => e.card = 2 ∧ v ∈ e)
  set U := 𝒯.biUnion           N
  have hU_sub : U.filter (fun e => v ∈ e) ⊆ E_v := by
    intro e he
    obtain ⟨heU, hve⟩ := 𝒜.mp                 he
    obtain ⟨c, _, hec⟩ := 𝒞.mp                  heU
    have he2 := 𝒜.mp                 (hNL2 c hec)
    exact 𝒜.mpr                 ⟨he2.1, he2.2, hve⟩
  have hsd : E_v \ U = E_v \ (U.filter fun e => v ∈ e) := by
    ext e; simp only [E_v, 𝒢               , 𝒜                ]; tauto
  have hbi : U.filter (fun e => v ∈ e) = 𝒯.biUnion           (fun c : Fin 4 => (N c).filter fun e => v ∈ e) := by
    ext e; simp only [U, 𝒜                , 𝒞                 , 𝒪              , true_and]
    constructor
    · rintro ⟨⟨c, hc⟩, hve⟩; exact ⟨c, hc, hve⟩
    · rintro ⟨c, hc, hve⟩; exact ⟨⟨c, hc⟩, hve⟩
  have hdisj : ((𝒯           : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun c => (N c).filter fun e => v ∈ e) := by
    intro c₁ _ c₂ _ hne
    exact (hNpair c₁ c₂ hne).mono (𝓍                    _ _) (𝓍                    _ _)
  have hcard_each : ∀ c : Fin 4, ((N c).filter fun e => v ∈ e).card =
      if v ∈ (N c).biUnion id then 1 else 0 := by
    intro c
    split_ifs with h
    · obtain ⟨e0, he0, hve0⟩ := 𝒞.mp                  h
      have hsing : (N c).filter (fun e => v ∈ e) = {e0} := by
        ext e; simp only [𝒜                , 𝒥                   ]
        constructor
        · rintro ⟨he, hve⟩
          by_contra hne
          exact 𝒦.mp                    (hNmatch c e he e0 he0 hne) hve hve0
        · rintro rfl; exact ⟨he0, hve0⟩
      rw [hsing, 𝓁                    ]
    · have hemp : (N c).filter (fun e => v ∈ e) = ∅ := by
        ext e; simp only [𝒜                , 𝒳                  , iff_false]
        rintro ⟨he, hve⟩; exact h (𝒞.mpr                  ⟨e, he, hve⟩)
      rw [hemp, 𝓙                ]
  have hU_card : (U.filter fun e => v ∈ e).card = hits N v := by
    rw [hbi, 𝓗                   hdisj]
    simp only [hcard_each, 𝓦               , 𝓪          ]
  have h1 := 𝒻                           hU_sub
  have hle := 𝒱                   hU_sub
  rw [← hsd, hU_card] at h1
  rw [hU_card] at hle
  change remDeg L N v = deg2 L v - hits N v at h1
  change hits N v ≤ deg2 L v at hle
  omega

private lemma valid4Match_insert (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (c : Fin 4) {x y : Fin 12} (hxy : x ≠ y)
    (he_rem : ({x, y} : Finset (Fin 12)) ∈ remEdges L N)
    (hxS : x ∉ supp L c3 c) (hyS : y ∉ supp L c3 c)
    (hxN : x ∉ (N c).biUnion id) (hyN : y ∉ (N c).biUnion id) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 12)),
      N' = 𝓘               N c (insert {x, y} (N c)) ∧
      Valid4Match L c3 N' ∧
      (∀ z : Fin 12, hits N' z = hits N z + if z = x ∨ z = y then 1 else 0) := by
  obtain ⟨hNL2, hNS, hNmatch, hNpair, hNdeg⟩ := hN
  let N' := 𝓘               N c (insert {x, y} (N c))
  have heL2 : ({x, y} : Finset (Fin 12)) ∈ L2 L := (𝒢.mp                he_rem).1
  have heNotU : ({x, y} : Finset (Fin 12)) ∉ 𝒯.biUnion           N := (𝒢.mp                he_rem).2
  have hN'_L2 : ∀ c', N' c' ⊆ L2 L := fun c' => by
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ]; exact 𝓓                    heL2 (hNL2 c')
    · rw [𝒴                     hc]; exact hNL2 c'
  have hN'_S : ∀ c', ∀ e ∈ N' c', Disjoint e (supp L c3 c') := fun c' e he => by
    dsimp only [N'] at he; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he
      rcases 𝒩.mp                 he with rfl | he'
      · rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz1
        rcases hz1 with rfl | rfl <;> contradiction
      · exact hNS c' e he'
    · rw [𝒴                     hc] at he; exact hNS c' e he
  have hN'_match : ∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c' e₁ he₁ e₂ he₂ hne
    dsimp only [N'] at he₁ he₂
    by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he₁ he₂
      rcases 𝒩.mp                 he₁ with rfl | he₁' <;>
      rcases 𝒩.mp                 he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz1
        rcases hz1 with rfl | rfl
        · exact hxN (𝒞.mpr                  ⟨e₂, he₂', hz2⟩)
        · exact hyN (𝒞.mpr                  ⟨e₂, he₂', hz2⟩)
      · rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz2
        rcases hz2 with rfl | rfl
        · exact hxN (𝒞.mpr                  ⟨e₁, he₁', hz1⟩)
        · exact hyN (𝒞.mpr                  ⟨e₁, he₁', hz1⟩)
      · exact hNmatch c' e₁ he₁' e₂ he₂' hne
    · rw [𝒴                     hc] at he₁ he₂; exact hNmatch c' e₁ he₁ e₂ he₂ hne
  have hN'_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂) := by
    intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c
    · subst h1; rw [𝒹                   , 𝒴                     hne.symm]
      rw [𝒦                   ]; intro e he1 he2
      rcases 𝒩.mp                 he1 with rfl | he1'
      · exact heNotU (𝒞.mpr                  ⟨c₂, 𝒪               _, he2⟩)
      · exact 𝒦.mp                    (hNpair c₁ c₂ hne) he1' he2
    · by_cases h2 : c₂ = c
      · subst h2; rw [𝒴                     h1, 𝒹                   ]
        rw [𝒦                   ]; intro e he1 he2
        rcases 𝒩.mp                 he2 with rfl | he2'
        · exact heNotU (𝒞.mpr                  ⟨c₁, 𝒪               _, he1⟩)
        · exact 𝒦.mp                    (hNpair c₁ c₂ hne) he1 he2'
      · rw [𝒴                     h1, 𝒴                     h2]; exact hNpair c₁ c₂ hne
  have hU_sub : 𝒯.biUnion           N ⊆ 𝒯.biUnion           N' := by
    intro e he; obtain ⟨c', _, he'⟩ := 𝒞.mp                  he
    refine 𝒞.mpr                  ⟨c', 𝒪               _, ?_⟩
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ]; exact 𝓔                        he'
    · rw [𝒴                     hc]; exact he'
  have hN'_valid : Valid4Match L c3 N' := ⟨hN'_L2, hN'_S, hN'_match, hN'_pair, fun v =>
    (𝒱                   (𝓧                         (Subset.refl _) hU_sub)).trans (hNdeg v)⟩
  refine ⟨N', rfl, hN'_valid, fun z => ?_⟩
  have hmem_c : z ∈ (N' c).biUnion id ↔ z ∈ (N c).biUnion id ∨ z = x ∨ z = y := by
    dsimp only [N']; rw [𝒹                   ]
    simp only [𝒞                 , 𝒩                , id_eq]
    constructor
    · rintro ⟨e, rfl | he, hze⟩
      · simp only [𝒩                , 𝒥                   ] at hze; exact Or.inr hze
      · exact Or.inl ⟨e, he, hze⟩
    · rintro (⟨e, he, hze⟩ | rfl | rfl)
      · exact ⟨e, Or.inr he, hze⟩
      · exact ⟨{z, y}, Or.inl rfl, by simp⟩
      · exact ⟨{x, z}, Or.inl rfl, by simp⟩
  by_cases hzx : z = x ∨ z = y
  · rw [if_pos hzx]
    have hzNotC : z ∉ (N c).biUnion id := by rcases hzx with rfl | rfl <;> assumption
    have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
        insert c (𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id) := by
      ext c'; simp only [𝒜                , 𝒪              , true_and, 𝒩                ]
      by_cases hc : c' = c
      · subst hc; simp [hmem_c, hzx]
      · simp [N', hc]
    rw [hits, hfilt, 𝒽                           ]
    exact fun hm => hzNotC (𝒜.mp                 hm).2
  · rw [if_neg hzx, 𝓮           ]
    have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
        𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id := by
      ext c'; simp only [𝒜                , 𝒪              , true_and]
      by_cases hc : c' = c
      · subst hc; simp [hmem_c, hzx]
      · simp [N', 𝒴                     hc]
    simp only [hits, hfilt]

private lemma valid4Match_replace_one (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (c : Fin 4) {a b u : Fin 12} (hab : a ≠ b)
    (he_old : ({a, b} : Finset (Fin 12)) ∈ N c)
    (he_new : ({a, u} : Finset (Fin 12)) ∈ remEdges L N)
    (huS : u ∉ supp L c3 c) (huN : u ∉ (N c).biUnion id)
    (hb_deg : remDeg L N b ≤ 7) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 12)),
      N' = 𝓘               N c (insert {a, u} ((N c).erase {a, b})) ∧
      Valid4Match L c3 N' ∧
      (∀ z : Fin 12,
        (z = u → remDeg L N' z = remDeg L N z - 1) ∧
        (z = b → remDeg L N' z = remDeg L N z + 1) ∧
        (z ≠ u → z ≠ b → remDeg L N' z = remDeg L N z)) ∧
      ({a, b} : Finset (Fin 12)) ∈ remEdges L N' := by
  have hN_orig := hN
  obtain ⟨hNL2, hNS, hNmatch, hNpair, hNdeg⟩ := hN
  let N' := 𝓘               N c (insert {a, u} ((N c).erase {a, b}))
  have hau : a ≠ u := fun h => huN (h ▸ 𝒞.mpr                  ⟨{a, b}, he_old, by simp⟩)
  have hbu : b ≠ u := fun h => huN (h ▸ 𝒞.mpr                  ⟨{a, b}, he_old, by simp⟩)
  have haS : a ∉ supp L c3 c := fun h => 𝒦.mp                    (hNS c {a, b} he_old) (by simp) h
  have he_new_L2 : ({a, u} : Finset (Fin 12)) ∈ L2 L := (𝒢.mp                he_new).1
  have he_new_notU : ({a, u} : Finset (Fin 12)) ∉ 𝒯.biUnion           N := (𝒢.mp                he_new).2
  have he_ne : ({a, u} : Finset (Fin 12)) ≠ {a, b} := fun h =>
    hbu (by
      have : b ∈ ({a, u} : Finset (Fin 12)) := h ▸ by simp
      simp only [𝒩                , 𝒥                   ] at this
      rcases this with h1 | h1
      · exact (hab h1.symm).elim
      · exact h1)
  have ha_not_er : a ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hae⟩ := 𝒞.mp                  h
    exact 𝒦.mp                    (hNmatch c e (𝒰                       he) {a, b} he_old (𝒷                      he)) hae (by simp)
  have hb_not_er : b ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hbe⟩ := 𝒞.mp                  h
    exact 𝒦.mp                    (hNmatch c e (𝒰                       he) {a, b} he_old (𝒷                      he)) hbe (by simp)
  have hu_not_er : u ∉ ((N c).erase {a, b}).biUnion id := fun h =>
    huN (by obtain ⟨e, he, hue⟩ := 𝒞.mp                  h; exact 𝒞.mpr                  ⟨e, 𝒰                       he, hue⟩)
  have hN'_L2 : ∀ c', N' c' ⊆ L2 L := fun c' => by
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ]
      exact 𝓓                    he_new_L2 ((𝓅                   _ _).trans (hNL2 c'))
    · rw [𝒴                     hc]; exact hNL2 c'
  have hN'_S : ∀ c', ∀ e ∈ N' c', Disjoint e (supp L c3 c') := fun c' e he => by
    dsimp only [N'] at he; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he
      rcases 𝒩.mp                 he with rfl | he'
      · rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz1
        rcases hz1 with rfl | rfl <;> contradiction
      · exact hNS c' e (𝒰                       he')
    · rw [𝒴                     hc] at he; exact hNS c' e he
  have hN'_match : ∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂
    by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he₁ he₂
      rcases 𝒩.mp                 he₁ with rfl | he₁' <;>
      rcases 𝒩.mp                 he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz1
        rcases hz1 with rfl | rfl
        · exact ha_not_er (𝒞.mpr                  ⟨e₂, he₂', hz2⟩)
        · exact hu_not_er (𝒞.mpr                  ⟨e₂, he₂', hz2⟩)
      · rw [𝒦                   ]; intro z hz1 hz2
        simp only [𝒩                , 𝒥                   ] at hz2
        rcases hz2 with rfl | rfl
        · exact ha_not_er (𝒞.mpr                  ⟨e₁, he₁', hz1⟩)
        · exact hu_not_er (𝒞.mpr                  ⟨e₁, he₁', hz1⟩)
      · exact hNmatch c' e₁ (𝒰                       he₁') e₂ (𝒰                       he₂') hne
    · rw [𝒴                     hc] at he₁ he₂; exact hNmatch c' e₁ he₁ e₂ he₂ hne
  have hN'_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂) := by
    intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c
    · subst h1; rw [𝒹                   , 𝒴                     hne.symm]
      rw [𝒦                   ]; intro e he1 he2
      rcases 𝒩.mp                 he1 with rfl | he1'
      · exact he_new_notU (𝒞.mpr                  ⟨c₂, 𝒪               _, he2⟩)
      · exact 𝒦.mp                    (hNpair c₁ c₂ hne) (𝒰                       he1') he2
    · by_cases h2 : c₂ = c
      · subst h2; rw [𝒴                     h1, 𝒹                   ]
        rw [𝒦                   ]; intro e he1 he2
        rcases 𝒩.mp                 he2 with rfl | he2'
        · exact he_new_notU (𝒞.mpr                  ⟨c₁, 𝒪               _, he1⟩)
        · exact 𝒦.mp                    (hNpair c₁ c₂ hne) he1 (𝒰                       he2')
      · rw [𝒴                     h1, 𝒴                     h2]; exact hNpair c₁ c₂ hne
  -- Compute hits N' z directly for all z!
  have hhits' : ∀ z : Fin 12,
      (z = u → hits N' z = hits N z + 1) ∧
      (z = b → hits N' z + 1 = hits N z) ∧
      (z ≠ u → z ≠ b → hits N' z = hits N z) := by
    intro z
    have hmem_Nc : ∀ z, z ∈ (N c).biUnion id ↔ z ∈ ((N c).erase {a, b}).biUnion id ∨ z = a ∨ z = b := by
      intro w; simp only [𝒞                 , 𝒿               , id_eq]
      constructor
      · rintro ⟨e, he, hwe⟩
        by_cases h : e = {a, b}
        · subst h; simp only [𝒩                , 𝒥                   ] at hwe; exact Or.inr hwe
        · exact Or.inl ⟨e, ⟨h, he⟩, hwe⟩
      · rintro (⟨e, ⟨_, he⟩, hwe⟩ | rfl | rfl)
        · exact ⟨e, he, hwe⟩
        · exact ⟨{w, b}, he_old, by simp⟩
        · exact ⟨{a, w}, he_old, by simp⟩
    have hmem_N'c : ∀ z, z ∈ (N' c).biUnion id ↔ z ∈ ((N c).erase {a, b}).biUnion id ∨ z = a ∨ z = u := by
      intro w; dsimp only [N']; rw [𝒹                   ]
      simp only [𝒞                 , 𝒩                , id_eq]
      constructor
      · rintro ⟨e, rfl | he, hwe⟩
        · simp only [𝒩                , 𝒥                   ] at hwe; exact Or.inr hwe
        · exact Or.inl ⟨e, he, hwe⟩
      · rintro (⟨e, he, hwe⟩ | rfl | rfl)
        · exact ⟨e, Or.inr he, hwe⟩
        · exact ⟨{w, u}, Or.inl rfl, by simp⟩
        · exact ⟨{a, w}, Or.inl rfl, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          insert c (𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id) := by
        ext c'; simp only [𝒜                , 𝒪              , true_and, 𝒩                ]
        by_cases hc : c' = c
        · subst hc; simp [hmem_N'c]
        · simp [N', hc]
      rw [hits, hfilt, 𝒽                           ]
      exact fun hm => huN (𝒜.mp                 hm).2
    · rintro rfl
      have hb_in : z ∈ (N c).biUnion id := 𝒞.mpr                  ⟨{a, z}, he_old, by simp⟩
      have hb_not' : z ∉ (N' c).biUnion id := by
        rw [hmem_N'c]; push Not; exact ⟨hb_not_er, hab.symm, hbu⟩
      have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id) =
          insert c (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) := by
        ext c'; simp only [𝒜                , 𝒪              , true_and, 𝒩                ]
        by_cases hc : c' = c
        · subst hc; simp [hb_in]
        · simp [N', hc]
      simp only [hits]
      rw [hfilt, 𝒽                           ]
      exact fun hm => hb_not' (𝒜.mp                 hm).2
    · intro hzu hzb
      have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id := by
        ext c'; simp only [𝒜                , 𝒪              , true_and]
        by_cases hc : c' = c
        · subst hc; rw [hmem_N'c, hmem_Nc]; simp [hzu, hzb]
        · simp [N', 𝒴                     hc]
      simp only [hits, hfilt]
  -- Now prove remDeg L N' z + hits N' z = deg2 L z (using only the first 4 fields of Valid4Match!)
  have hacc' : ∀ z : Fin 12, remDeg L N' z + hits N' z = deg2 L z := by
    intro z
    set E_z := L.filter (fun e => e.card = 2 ∧ z ∈ e)
    set U' := 𝒯.biUnion           N'
    have hU'_sub : U'.filter (fun e => z ∈ e) ⊆ E_z := by
      intro e he; obtain ⟨heU, hze⟩ := 𝒜.mp                 he
      obtain ⟨c', _, hec'⟩ := 𝒞.mp                  heU
      have he2 := 𝒜.mp                 (hN'_L2 c' hec')
      exact 𝒜.mpr                 ⟨he2.1, he2.2, hze⟩
    have hsd : E_z \ U' = E_z \ (U'.filter fun e => z ∈ e) := by
      ext e; simp only [E_z, 𝒢               , 𝒜                ]; tauto
    have hbi : U'.filter (fun e => z ∈ e) = 𝒯.biUnion           (fun c' : Fin 4 => (N' c').filter fun e => z ∈ e) := by
      ext e; simp only [U', 𝒜                , 𝒞                 , 𝒪              , true_and]
      constructor
      · rintro ⟨⟨c', hc'⟩, hze⟩; exact ⟨c', hc', hze⟩
      · rintro ⟨c', hc', hze⟩; exact ⟨⟨c', hc'⟩, hze⟩
    have hdisj : ((𝒯           : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun c' => (N' c').filter fun e => z ∈ e) :=
      fun c₁ _ c₂ _ hne => (hN'_pair c₁ c₂ hne).mono (𝓍                    _ _) (𝓍                    _ _)
    have hcard_each : ∀ c' : Fin 4, ((N' c').filter fun e => z ∈ e).card =
        if z ∈ (N' c').biUnion id then 1 else 0 := by
      intro c'; split_ifs with h
      · obtain ⟨e0, he0, hze0⟩ := 𝒞.mp                  h
        have hsing : (N' c').filter (fun e => z ∈ e) = {e0} := by
          ext e; simp only [𝒜                , 𝒥                   ]
          constructor
          · rintro ⟨he, hze⟩; by_contra hne
            exact 𝒦.mp                    (hN'_match c' e he e0 he0 hne) hze hze0
          · rintro rfl; exact ⟨he0, hze0⟩
        rw [hsing, 𝓁                    ]
      · have hemp : (N' c').filter (fun e => z ∈ e) = ∅ := by
          ext e; simp only [𝒜                , 𝒳                  , iff_false]
          rintro ⟨he, hze⟩; exact h (𝒞.mpr                  ⟨e, he, hze⟩)
        rw [hemp, 𝓙                ]
    have hU'_card : (U'.filter fun e => z ∈ e).card = hits N' z := by
      rw [hbi, 𝓗                   hdisj]; simp only [hcard_each, 𝓦               , 𝓪          ]
    have h1 := 𝒻                           hU'_sub
    have hle := 𝒱                   hU'_sub
    rw [← hsd, hU'_card] at h1
    rw [hU'_card] at hle
    change remDeg L N' z = deg2 L z - hits N' z at h1
    change hits N' z ≤ deg2 L z at hle
    omega
  have hdeg_rel : ∀ z : Fin 12,
      (z = u → remDeg L N' z = remDeg L N z - 1) ∧
      (z = b → remDeg L N' z = remDeg L N z + 1) ∧
      (z ≠ u → z ≠ b → remDeg L N' z = remDeg L N z) := by
    intro z
    have h0 := remDeg_add_hits L c3 hN_orig z
    have h1 := hacc' z
    obtain ⟨hu1, hb1, ho1⟩ := hhits' z
    exact ⟨fun h => by have := hu1 h; omega, fun h => by have := hb1 h; omega, fun h1' h2' => by have := ho1 h1' h2'; omega⟩
  have hN'_deg : ∀ z : Fin 12, remDeg L N' z ≤ 8 := fun z => by
    by_cases hzu : z = u
    · have := (hdeg_rel z).1 hzu; have := hNdeg z; omega
    · by_cases hzb : z = b
      · have := (hdeg_rel z).2.1 hzb; subst hzb; omega
      · have := (hdeg_rel z).2.2 hzu hzb; have := hNdeg z; omega
  have hab_rem : ({a, b} : Finset (Fin 12)) ∈ remEdges L N' := by
    refine 𝒢.mpr                ⟨hNL2 c he_old, fun hmem => ?_⟩
    obtain ⟨c', _, he'⟩ := 𝒞.mp                  hmem
    dsimp only [N'] at he'
    by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he'
      rcases 𝒩.mp                 he' with h | h
      · exact he_ne h.symm
      · exact (𝒷                      h) rfl
    · rw [𝒴                     hc] at he'
      exact 𝒦.mp                    (hNpair c' c hc) he' he_old
  exact ⟨N', rfl, ⟨hN'_L2, hN'_S, hN'_match, hN'_pair, hN'_deg⟩, hdeg_rel, hab_rem⟩

private lemma valid4Match_replace_two (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (c : Fin 4) {a b u₁ u₂ : Fin 12} (hab : a ≠ b) (hu12 : u₁ ≠ u₂)
    (he_old : ({a, b} : Finset (Fin 12)) ∈ N c)
    (he_new1 : ({a, u₁} : Finset (Fin 12)) ∈ remEdges L N)
    (he_new2 : ({b, u₂} : Finset (Fin 12)) ∈ remEdges L N)
    (hu₁S : u₁ ∉ supp L c3 c) (hu₂S : u₂ ∉ supp L c3 c)
    (hu₁N : u₁ ∉ (N c).biUnion id) (hu₂N : u₂ ∉ (N c).biUnion id) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 12)),
      N' = 𝓘               N c (insert {a, u₁} (insert {b, u₂} ((N c).erase {a, b}))) ∧
      Valid4Match L c3 N' ∧
      (∀ z : Fin 12, hits N' z = hits N z + if z = u₁ ∨ z = u₂ then 1 else 0) := by
  have hN_orig := hN
  obtain ⟨hNL2, hNS, hNmatch, hNpair, hNdeg⟩ := hN
  let N' := 𝓘               N c (insert {a, u₁} (insert {b, u₂} ((N c).erase {a, b})))
  have haS : a ∉ supp L c3 c := fun h => 𝒦.mp                    (hNS c {a, b} he_old) (by simp) h
  have hbS : b ∉ supp L c3 c := fun h => 𝒦.mp                    (hNS c {a, b} he_old) (by simp) h
  have hau₁ : a ≠ u₁ := fun h => hu₁N (h ▸ 𝒞.mpr                  ⟨{a, b}, he_old, by simp⟩)
  have hbu₁ : b ≠ u₁ := fun h => hu₁N (h ▸ 𝒞.mpr                  ⟨{a, b}, he_old, by simp⟩)
  have hau₂ : a ≠ u₂ := fun h => hu₂N (h ▸ 𝒞.mpr                  ⟨{a, b}, he_old, by simp⟩)
  have hbu₂ : b ≠ u₂ := fun h => hu₂N (h ▸ 𝒞.mpr                  ⟨{a, b}, he_old, by simp⟩)
  have ha_not_er : a ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hae⟩ := 𝒞.mp                  h
    exact 𝒦.mp                    (hNmatch c e (𝒰                       he) {a, b} he_old (𝒷                      he)) hae (by simp)
  have hb_not_er : b ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hbe⟩ := 𝒞.mp                  h
    exact 𝒦.mp                    (hNmatch c e (𝒰                       he) {a, b} he_old (𝒷                      he)) hbe (by simp)
  have hu₁_not_er : u₁ ∉ ((N c).erase {a, b}).biUnion id := fun h =>
    hu₁N (by obtain ⟨e, he, hue⟩ := 𝒞.mp                  h; exact 𝒞.mpr                  ⟨e, 𝒰                       he, hue⟩)
  have hu₂_not_er : u₂ ∉ ((N c).erase {a, b}).biUnion id := fun h =>
    hu₂N (by obtain ⟨e, he, hue⟩ := 𝒞.mp                  h; exact 𝒞.mpr                  ⟨e, 𝒰                       he, hue⟩)
  have hN'_L2 : ∀ c', N' c' ⊆ L2 L := fun c' => by
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ]
      exact 𝓓                    (𝒢.mp                he_new1).1
        (𝓓                    (𝒢.mp                he_new2).1 ((𝓅                   _ _).trans (hNL2 c')))
    · rw [𝒴                     hc]; exact hNL2 c'
  have hN'_S : ∀ c', ∀ e ∈ N' c', Disjoint e (supp L c3 c') := fun c' e he => by
    dsimp only [N'] at he; by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he
      rcases 𝒩.mp                 he with rfl | he'
      · rw [𝒦                   ]; intro z hz1 hz2; simp at hz1; rcases hz1 with rfl | rfl <;> contradiction
      · rcases 𝒩.mp                 he' with rfl | he''
        · rw [𝒦                   ]; intro z hz1 hz2; simp at hz1; rcases hz1 with rfl | rfl <;> contradiction
        · exact hNS c' e (𝒰                       he'')
    · rw [𝒴                     hc] at he; exact hNS c' e he
  have hdisj_new : Disjoint ({a, u₁} : Finset (Fin 12)) {b, u₂} := by
    rw [𝒦                   ]; intro z hz1 hz2; simp at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · exact hab rfl
    · exact hau₂ rfl
    · exact hbu₁ rfl
    · exact hu12 rfl
  have hN'_match : ∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂
    by_cases hc : c' = c
    · subst hc; rw [𝒹                   ] at he₁ he₂
      rcases 𝒩.mp                 he₁ with rfl | he₁'
      · rcases 𝒩.mp                 he₂ with rfl | he₂'
        · exact (hne rfl).elim
        · rcases 𝒩.mp                 he₂' with rfl | he₂''
          · exact hdisj_new
          · rw [𝒦                   ]; intro z hz1 hz2; simp at hz1
            rcases hz1 with rfl | rfl
            · exact ha_not_er (𝒞.mpr                  ⟨e₂, he₂'', hz2⟩)
            · exact hu₁_not_er (𝒞.mpr                  ⟨e₂, he₂'', hz2⟩)
      · rcases 𝒩.mp                 he₁' with rfl | he₁''
        · rcases 𝒩.mp                 he₂ with rfl | he₂'
          · exact hdisj_new.symm
          · rcases 𝒩.mp                 he₂' with rfl | he₂''
            · exact (hne rfl).elim
            · rw [𝒦                   ]; intro z hz1 hz2; simp at hz1
              rcases hz1 with rfl | rfl
              · exact hb_not_er (𝒞.mpr                  ⟨e₂, he₂'', hz2⟩)
              · exact hu₂_not_er (𝒞.mpr                  ⟨e₂, he₂'', hz2⟩)
        · rcases 𝒩.mp                 he₂ with rfl | he₂'
          · rw [𝒦                   ]; intro z hz1 hz2; simp at hz2
            rcases hz2 with rfl | rfl
            · exact ha_not_er (𝒞.mpr                  ⟨e₁, he₁'', hz1⟩)
            · exact hu₁_not_er (𝒞.mpr                  ⟨e₁, he₁'', hz1⟩)
          · rcases 𝒩.mp                 he₂' with rfl | he₂''
            · rw [𝒦                   ]; intro z hz1 hz2; simp at hz2
              rcases hz2 with rfl | rfl
              · exact hb_not_er (𝒞.mpr                  ⟨e₁, he₁'', hz1⟩)
              · exact hu₂_not_er (𝒞.mpr                  ⟨e₁, he₁'', hz1⟩)
            · exact hNmatch c' e₁ (𝒰                       he₁'') e₂ (𝒰                       he₂'') hne
    · rw [𝒴                     hc] at he₁ he₂; exact hNmatch c' e₁ he₁ e₂ he₂ hne
  have hN'_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂) := by
    intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c
    · subst h1; rw [𝒹                   , 𝒴                     hne.symm]
      rw [𝒦                   ]; intro e he1 he2
      rcases 𝒩.mp                 he1 with rfl | he1'
      · exact (𝒢.mp                he_new1).2 (𝒞.mpr                  ⟨c₂, 𝒪               _, he2⟩)
      · rcases 𝒩.mp                 he1' with rfl | he1''
        · exact (𝒢.mp                he_new2).2 (𝒞.mpr                  ⟨c₂, 𝒪               _, he2⟩)
        · exact 𝒦.mp                    (hNpair c₁ c₂ hne) (𝒰                       he1'') he2
    · by_cases h2 : c₂ = c
      · subst h2; rw [𝒴                     h1, 𝒹                   ]
        rw [𝒦                   ]; intro e he1 he2
        rcases 𝒩.mp                 he2 with rfl | he2'
        · exact (𝒢.mp                he_new1).2 (𝒞.mpr                  ⟨c₁, 𝒪               _, he1⟩)
        · rcases 𝒩.mp                 he2' with rfl | he2''
          · exact (𝒢.mp                he_new2).2 (𝒞.mpr                  ⟨c₁, 𝒪               _, he1⟩)
          · exact 𝒦.mp                    (hNpair c₁ c₂ hne) he1 (𝒰                       he2'')
      · rw [𝒴                     h1, 𝒴                     h2]; exact hNpair c₁ c₂ hne
  have hhits' : ∀ z : Fin 12, hits N' z = hits N z + if z = u₁ ∨ z = u₂ then 1 else 0 := by
    intro z
    have hmem_Nc : z ∈ (N c).biUnion id ↔ z ∈ ((N c).erase {a, b}).biUnion id ∨ z = a ∨ z = b := by
      simp only [𝒞                 , 𝒿               , id_eq]
      constructor
      · rintro ⟨e, he, hze⟩
        by_cases h : e = {a, b}
        · subst h; simp only [𝒩                , 𝒥                   ] at hze; exact Or.inr hze
        · exact Or.inl ⟨e, ⟨h, he⟩, hze⟩
      · rintro (⟨e, ⟨_, he⟩, hze⟩ | rfl | rfl)
        · exact ⟨e, he, hze⟩
        · exact ⟨{z, b}, he_old, by simp⟩
        · exact ⟨{a, z}, he_old, by simp⟩
    have hmem_N'c : z ∈ (N' c).biUnion id ↔
        z ∈ ((N c).erase {a, b}).biUnion id ∨ z = a ∨ z = b ∨ z = u₁ ∨ z = u₂ := by
      dsimp only [N']; rw [𝒹                   ]
      simp only [𝒞                 , 𝒩                , id_eq]
      constructor
      · rintro ⟨e, rfl | rfl | he, hze⟩
        · simp only [𝒩                , 𝒥                   ] at hze
          rcases hze with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · simp only [𝒩                , 𝒥                   ] at hze
          rcases hze with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inl ⟨e, he, hze⟩
      · rintro (⟨e, he, hze⟩ | rfl | rfl | rfl | rfl)
        · exact ⟨e, Or.inr (Or.inr he), hze⟩
        · exact ⟨{z, u₁}, Or.inl rfl, by simp⟩
        · exact ⟨{z, u₂}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨{a, z}, Or.inl rfl, by simp⟩
        · exact ⟨{b, z}, Or.inr (Or.inl rfl), by simp⟩
    by_cases hzu : z = u₁ ∨ z = u₂
    · rw [if_pos hzu]
      have hzNotC : z ∉ (N c).biUnion id := by rcases hzu with rfl | rfl <;> assumption
      have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          insert c (𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id) := by
        ext c'; simp only [𝒜                , 𝒪              , true_and, 𝒩                ]
        by_cases hc : c' = c
        · subst hc; rw [hmem_N'c]
          rcases hzu with h | h
          · simp [h]
          · simp [h]
        · simp [N', hc]
      rw [hits, hfilt, 𝒽                           ]
      exact fun hm => hzNotC (𝒜.mp                 hm).2
    · rw [if_neg hzu, 𝓮           ]
      have hfilt : (𝒯.filter           fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          𝒯.filter           fun c' : Fin 4 => z ∈ (N c').biUnion id := by
        ext c'; simp only [𝒜                , 𝒪              , true_and]
        by_cases hc : c' = c
        · subst hc; rw [hmem_N'c, hmem_Nc]; push Not at hzu; simp [hzu.1, hzu.2]
        · simp [N', 𝒴                     hc]
      simp only [hits, hfilt]
  have hacc' : ∀ z : Fin 12, remDeg L N' z + hits N' z = deg2 L z := by
    intro z
    set E_z := L.filter (fun e => e.card = 2 ∧ z ∈ e)
    set U' := 𝒯.biUnion           N'
    have hU'_sub : U'.filter (fun e => z ∈ e) ⊆ E_z := by
      intro e he; obtain ⟨heU, hze⟩ := 𝒜.mp                 he
      obtain ⟨c', _, hec'⟩ := 𝒞.mp                  heU
      have he2 := 𝒜.mp                 (hN'_L2 c' hec')
      exact 𝒜.mpr                 ⟨he2.1, he2.2, hze⟩
    have hsd : E_z \ U' = E_z \ (U'.filter fun e => z ∈ e) := by
      ext e; simp only [E_z, 𝒢               , 𝒜                ]; tauto
    have hbi : U'.filter (fun e => z ∈ e) = 𝒯.biUnion           (fun c' : Fin 4 => (N' c').filter fun e => z ∈ e) := by
      ext e; simp only [U', 𝒜                , 𝒞                 , 𝒪              , true_and]
      constructor
      · rintro ⟨⟨c', hc'⟩, hze⟩; exact ⟨c', hc', hze⟩
      · rintro ⟨c', hc', hze⟩; exact ⟨⟨c', hc'⟩, hze⟩
    have hdisj : ((𝒯           : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun c' => (N' c').filter fun e => z ∈ e) :=
      fun c₁ _ c₂ _ hne => (hN'_pair c₁ c₂ hne).mono (𝓍                    _ _) (𝓍                    _ _)
    have hcard_each : ∀ c' : Fin 4, ((N' c').filter fun e => z ∈ e).card =
        if z ∈ (N' c').biUnion id then 1 else 0 := by
      intro c'; split_ifs with h
      · obtain ⟨e0, he0, hze0⟩ := 𝒞.mp                  h
        have hsing : (N' c').filter (fun e => z ∈ e) = {e0} := by
          ext e; simp only [𝒜                , 𝒥                   ]
          constructor
          · rintro ⟨he, hze⟩; by_contra hne
            exact 𝒦.mp                    (hN'_match c' e he e0 he0 hne) hze hze0
          · rintro rfl; exact ⟨he0, hze0⟩
        rw [hsing, 𝓁                    ]
      · have hemp : (N' c').filter (fun e => z ∈ e) = ∅ := by
          ext e; simp only [𝒜                , 𝒳                  , iff_false]
          rintro ⟨he, hze⟩; exact h (𝒞.mpr                  ⟨e, he, hze⟩)
        rw [hemp, 𝓙                ]
    have hU'_card : (U'.filter fun e => z ∈ e).card = hits N' z := by
      rw [hbi, 𝓗                   hdisj]; simp only [hcard_each, 𝓦               , 𝓪          ]
    have h1 := 𝒻                           hU'_sub
    have hle := 𝒱                   hU'_sub
    rw [← hsd, hU'_card] at h1
    rw [hU'_card] at hle
    change remDeg L N' z = deg2 L z - hits N' z at h1
    change hits N' z ≤ deg2 L z at hle
    omega
  have hN'_deg : ∀ z : Fin 12, remDeg L N' z ≤ 8 := fun z => by
    have h0 := remDeg_add_hits L c3 hN_orig z
    have h1 := hacc' z
    have h2 := hhits' z
    have h3 := hNdeg z
    omega
  exact ⟨N', rfl, ⟨hN'_L2, hN'_S, hN'_match, hN'_pair, hN'_deg⟩, hhits'⟩

-- Lemmas 1, 2, 3 on any minimum-`|tightSet|` Valid4Match
private lemma min4_no_free_edge (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    (c : Fin 4) {x y : Fin 12} (hxy : x ≠ y)
    (hxT : x ∈ tightSet L N) (he_rem : ({x, y} : Finset (Fin 12)) ∈ remEdges L N)
    (hxS : x ∉ supp L c3 c) (hyS : y ∉ supp L c3 c) :
    x ∈ (N c).biUnion id ∨ y ∈ (N c).biUnion id := by
  by_contra hnot
  push Not at hnot
  obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_insert L c3 hN c hxy he_rem hxS hyS hnot.1 hnot.2
  have hsub : tightSet L N' ⊆ (tightSet L N).erase x := by
    intro z hz
    have hz8' : remDeg L N' z = 8 := (𝒜.mp                 hz).2
    have h0 := remDeg_add_hits L c3 hN z
    have h1 := remDeg_add_hits L c3 hN'_val z
    have h2 := hhits' z
    have hle8 := hN.2.2.2.2 z
    refine 𝒿.mpr                ⟨?_, 𝒜.mpr                 ⟨𝒪               _, ?_⟩⟩
    · intro hzx; subst hzx
      have hx8 : remDeg L N z = 8 := (𝒜.mp                 hxT).2
      simp only [true_or, if_true] at h2; omega
    · split_ifs at h2 <;> omega
  have hlt : (tightSet L N').card < (tightSet L N).card := by
    have := 𝒱                   hsub
    have := 𝒲                         hxT
    omega
  have := hmin _ hN'_val
  omega

private lemma min4_edge_struct (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    {u v : Fin 12} (huv : u ≠ v)
    (huT : u ∈ tightSet L N) (hvT : v ∈ tightSet L N)
    (he_rem : ({u, v} : Finset (Fin 12)) ∈ remEdges L N) :
    u ∈ V9 L ∧ v ∈ V9 L ∧
    ∃ (cu hu cv hv : Fin 4),
      u ∈ supp L c3 cu ∧ v ∈ supp L c3 cv ∧
      u ∈ (N hu).biUnion id ∧ v ∈ (N hv).biUnion id ∧
      (∀ c, u ∈ (N c).biUnion id → c = hu) ∧
      (∀ c, v ∈ (N c).biUnion id → c = hv) ∧
      cu ≠ hu ∧ cu ≠ cv ∧ cu ≠ hv ∧ hu ≠ cv ∧ hu ≠ hv ∧ cv ≠ hv := by
  have hu8_rem : remDeg L N u = 8 := (𝒜.mp                 huT).2
  have hv8_rem : remDeg L N v = 8 := (𝒜.mp                 hvT).2
  have hu_acc := remDeg_add_hits L c3 hN u
  have hv_acc := remDeg_add_hits L c3 hN v
  have hu_le9 : deg2 L u ≤ 9 := deg2_le_9 L hsize hlin hcov hw12 u
  have hv_le9 : deg2 L v ≤ 9 := deg2_le_9 L hsize hlin hcov hw12 v
  have hu_ge8 : 8 ≤ deg2 L u := by omega
  have hv_ge8 : 8 ≤ deg2 L v := by omega
  obtain ⟨cu, hcu_in, hcu_uniq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hu_ge8
  obtain ⟨cv, hcv_in, hcv_uniq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hv_ge8
  set A := (𝒯           : Finset (Fin 4)).filter (fun c => c ≠ cu ∧ c ≠ cv)
  have hA_sub : A ⊆ (𝒯.filter           fun c : Fin 4 => u ∈ (N c).biUnion id) ∪
      (𝒯.filter           fun c : Fin 4 => v ∈ (N c).biUnion id) := by
    intro c hc
    obtain ⟨_, h1, h2⟩ := 𝒜.mp                 hc
    have huNot : u ∉ supp L c3 c := fun h => h1 (hcu_uniq c h)
    have hvNot : v ∉ supp L c3 c := fun h => h2 (hcv_uniq c h)
    rcases min4_no_free_edge L c3 hN hmin c huv huT he_rem huNot hvNot with huN | hvN
    · exact 𝓑                     _ (𝒜.mpr                 ⟨𝒪               _, huN⟩)
    · exact 𝓉                      _ (𝒜.mpr                 ⟨𝒪               _, hvN⟩)
  have hA_le : A.card ≤ hits N u + hits N v :=
    (𝒱                   hA_sub).trans (𝓣                    _ _)
  have hA_eq : A = 𝒯           \ ({cu, cv} : Finset (Fin 4)) := by
    ext c; simp only [A, 𝒜                , 𝒢               , 𝒪              , true_and,
      𝒩                , 𝒥                   , not_or]
  have hA_card : A.card = 4 - ({cu, cv} : Finset (Fin 4)).card := by
    rw [hA_eq, 𝒻                           (𝓐                  _), 𝓏               , 𝓎               ]
  have hcu_ne_cv : cu ≠ cv := by
    intro h; subst h; simp only [𝓢                       , 𝓁                    ] at hA_card; omega
  rw [𝓀                hcu_ne_cv] at hA_card
  have hhu1 : hits N u = 1 := by omega
  have hhv1 : hits N v = 1 := by omega
  obtain ⟨hu, hhu_eq⟩ := 𝓂.mp                  hhu1
  obtain ⟨hv, hhv_eq⟩ := 𝓂.mp                  hhv1
  have hhu_in : u ∈ (N hu).biUnion id := by
    have : hu ∈ 𝒯.filter           (fun c : Fin 4 => u ∈ (N c).biUnion id) := by rw [hhu_eq]; simp
    exact (𝒜.mp                 this).2
  have hhv_in : v ∈ (N hv).biUnion id := by
    have : hv ∈ 𝒯.filter           (fun c : Fin 4 => v ∈ (N c).biUnion id) := by rw [hhv_eq]; simp
    exact (𝒜.mp                 this).2
  have hhu_uniq : ∀ c, u ∈ (N c).biUnion id → c = hu := fun c hc => by
    have : c ∈ 𝒯.filter           (fun c : Fin 4 => u ∈ (N c).biUnion id) := 𝒜.mpr                 ⟨𝒪               _, hc⟩
    rw [hhu_eq] at this; exact 𝒥.mp                    this
  have hhv_uniq : ∀ c, v ∈ (N c).biUnion id → c = hv := fun c hc => by
    have : c ∈ 𝒯.filter           (fun c : Fin 4 => v ∈ (N c).biUnion id) := 𝒜.mpr                 ⟨𝒪               _, hc⟩
    rw [hhv_eq] at this; exact 𝒥.mp                    this
  have hcu_ne_hu : cu ≠ hu := by
    intro h; subst h
    obtain ⟨e, he, hue⟩ := 𝒞.mp                  hhu_in
    exact 𝒦.mp                    (hN.2.1 cu e he) hue hcu_in
  have hcv_ne_hv : cv ≠ hv := by
    intro h; subst h
    obtain ⟨e, he, hve⟩ := 𝒞.mp                  hhv_in
    exact 𝒦.mp                    (hN.2.1 cv e he) hve hcv_in
  have hA_eq_pair : A = {hu, hv} := by
    have hsub2 : A ⊆ {hu, hv} := by
      intro c hc
      rcases 𝓃.mp                (hA_sub hc) with h1 | h2
      · rw [hhu_eq, 𝒥                   ] at h1; exact h1 ▸ by simp
      · rw [hhv_eq, 𝒥                   ] at h2; exact h2 ▸ by simp
    have hne : hu ≠ hv := by
      intro h; subst h; simp only [𝓢                       ] at hsub2
      have := 𝒱                   hsub2; rw [𝓁                    ] at this; omega
    exact 𝒵                              hsub2 (by rw [𝓀                hne]; omega)
  have hhu_A : hu ∈ A := by rw [hA_eq_pair]; simp
  have hhv_A : hv ∈ A := by rw [hA_eq_pair]; simp
  have hhu_ne_hv : hu ≠ hv := by
    intro h; subst h; rw [𝓢                       ] at hA_eq_pair
    have := congrArg 𝓻           hA_eq_pair; rw [𝓁                    ] at this; omega
  refine ⟨𝒜.mpr                 ⟨𝒪               _, by omega⟩,
    𝒜.mpr                 ⟨𝒪               _, by omega⟩,
    cu, hu, cv, hv, hcu_in, hcv_in, hhu_in, hhv_in, hhu_uniq, hhv_uniq,
    hcu_ne_hu, hcu_ne_cv, (𝒜.mp                 hhv_A).2.1.symm,
    (𝒜.mp                 hhu_A).2.2, hhu_ne_hv, hcv_ne_hv⟩

private lemma min4_same_pair_same_ch (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    {u₁ u₂ : Fin 12} (hu₁T : u₁ ∈ tightSet L N) (hu₂T : u₂ ∈ tightSet L N)
    {c₁ h₁ c₂ h₂ : Fin 4}
    (hc₁ : u₁ ∈ supp L c3 c₁) (hh₁ : ∀ c, u₁ ∈ (N c).biUnion id → c = h₁)
    (hc₂ : u₂ ∈ supp L c3 c₂) (hh₂ : ∀ c, u₂ ∈ (N c).biUnion id → c = h₂)
    (hpair : ({c₁, h₁} : Finset (Fin 4)) = {c₂, h₂}) :
    c₁ = c₂ ∧ h₁ = h₂ := by
  by_cases hcc : c₁ = c₂
  · subst hcc
    have hhh : h₁ = h₂ := by
      by_contra hne
      have h1_in : h₁ ∈ ({c₁, h₂} : Finset (Fin 4)) := hpair ▸ by simp
      have h2_in : h₂ ∈ ({c₁, h₁} : Finset (Fin 4)) := hpair.symm ▸ by simp
      simp only [𝒩                , 𝒥                   ] at h1_in h2_in
      rcases h1_in with rfl | rfl
      · rcases h2_in with rfl | rfl <;> exact hne rfl
      · exact hne rfl
    exact ⟨rfl, hhh⟩
  · exfalso
    have h12 : u₁ ≠ u₂ := by
      intro h; subst h
      have hu8 : 8 ≤ deg2 L u₁ := by
        have := remDeg_add_hits L c3 hN u₁
        have := (𝒜.mp                 hu₁T).2; omega
      obtain ⟨c, _, huq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hu8
      exact hcc ((huq c₁ hc₁).trans (huq c₂ hc₂).symm)
    have hhh : h₁ ≠ h₂ := by
      intro h; subst h
      have hc1_in : c₁ ∈ ({c₂, h₁} : Finset (Fin 4)) := hpair ▸ by simp
      have hc2_in : c₂ ∈ ({c₁, h₁} : Finset (Fin 4)) := hpair.symm ▸ by simp
      simp only [𝒩                , 𝒥                   ] at hc1_in hc2_in
      rcases hc1_in with rfl | rfl
      · exact hcc rfl
      · rcases hc2_in with rfl | rfl <;> exact hcc rfl
    have hu₁_ge8 : 8 ≤ deg2 L u₁ := by
      have := remDeg_add_hits L c3 hN u₁; have := (𝒜.mp                 hu₁T).2; omega
    have hu₂_ge8 : 8 ≤ deg2 L u₂ := by
      have := remDeg_add_hits L c3 hN u₂; have := (𝒜.mp                 hu₂T).2; omega
    obtain ⟨b₁, hb₁, hu₁b₁, _, huq₁⟩ := deg_ge8_unique L hsize hlin hcov hw12 hu₁_ge8
    obtain ⟨b₂, hb₂, hu₂b₂, _, huq₂⟩ := deg_ge8_unique L hsize hlin hcov hw12 hu₂_ge8
    have hbne : b₁ ≠ b₂ := by
      intro h; subst h
      have hc1' : c3 ⟨b₁, hb₁⟩ = c₁ := by
        obtain ⟨_, _, huniq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hu₁_ge8
        exact (huniq _ ((mem_supp_iff L c3 _ u₁).mpr ⟨b₁, hb₁, hu₁b₁, rfl⟩)).trans (huniq c₁ hc₁).symm
      have hc2' : c3 ⟨b₁, hb₁⟩ = c₂ := by
        obtain ⟨_, _, huniq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hu₂_ge8
        exact (huniq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨b₁, hb₁, hu₂b₂, rfl⟩)).trans (huniq c₂ hc₂).symm
      exact hcc (hc1'.symm.trans hc2')
    have heL2 : ({u₁, u₂} : Finset (Fin 12)) ∈ L2 L :=
      E19H3R1Analytic.pair_mem_L2_of_unique_diff_block L hsize hcov h12 hbne huq₁ huq₂
    have heNotU : ({u₁, u₂} : Finset (Fin 12)) ∉ 𝒯.biUnion           N := by
      intro hmem
      obtain ⟨c, _, hec⟩ := 𝒞.mp                  hmem
      have h1' := hh₁ c (𝒞.mpr                  ⟨{u₁, u₂}, hec, by simp⟩)
      have h2' := hh₂ c (𝒞.mpr                  ⟨{u₁, u₂}, hec, by simp⟩)
      exact hhh (h1'.symm.trans h2')
    obtain ⟨_, _, cu', hu', cv', hv', hcu', hcv', hhu', hhv', _, _, _, hne1, hne2, hne3, hne4, _⟩ :=
      min4_edge_struct L hsize hlin hcov hw12 c3 hN hmin h12 hu₁T hu₂T (𝒢.mpr                ⟨heL2, heNotU⟩)
    obtain ⟨_, _, huniq1⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hu₁_ge8
    obtain ⟨_, _, huniq2⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hu₂_ge8
    have hcu_eq : cu' = c₁ := (huniq1 cu' hcu').trans (huniq1 c₁ hc₁).symm
    have hcv_eq : cv' = c₂ := (huniq2 cv' hcv').trans (huniq2 c₂ hc₂).symm
    have hhu_eq : hu' = h₁ := hh₁ hu' hhu'
    have hhv_eq : hv' = h₂ := hh₂ hv' hhv'
    rw [hcu_eq] at hne1 hne2
    rw [hcv_eq] at hne1
    rw [hhv_eq] at hne2
    have hc₁_in : c₁ ∈ ({c₂, h₂} : Finset (Fin 4)) := hpair ▸ by simp
    simp only [𝒩                , 𝒥                   ] at hc₁_in
    rcases hc₁_in with rfl | rfl
    · exact hne1 rfl
    · exact hne2 rfl

-- Lemma 4: No K_{2,2} in tightSet L N!
private lemma min4_no_K22 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {N : Fin 4 → Finset (Finset (Fin 12))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    {cu hu cv hv : Fin 4}
    (hcu_hu : cu ≠ hu) (hcu_cv : cu ≠ cv) (hcu_hv : cu ≠ hv)
    (hhu_cv : hu ≠ cv) (hhu_hv : hu ≠ hv) (hcv_hv : cv ≠ hv)
    {u₁ u₂ v₁ v₂ : Fin 12} (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (hu₁T : u₁ ∈ tightSet L N) (hu₂T : u₂ ∈ tightSet L N)
    (hv₁T : v₁ ∈ tightSet L N) (hv₂T : v₂ ∈ tightSet L N)
    (hu₁c : u₁ ∈ supp L c3 cu) (hu₂c : u₂ ∈ supp L c3 cu)
    (hv₁c : v₁ ∈ supp L c3 cv) (hv₂c : v₂ ∈ supp L c3 cv)
    (hu₁h : u₁ ∈ (N hu).biUnion id) (hu₂h : u₂ ∈ (N hu).biUnion id)
    (hv₁h : v₁ ∈ (N hv).biUnion id) (hv₂h : v₂ ∈ (N hv).biUnion id)
    (hu₁hu : ∀ c, u₁ ∈ (N c).biUnion id → c = hu) (hu₂hu : ∀ c, u₂ ∈ (N c).biUnion id → c = hu)
    (hv₁hu : ∀ c, v₁ ∈ (N c).biUnion id → c = hv) (hv₂hu : ∀ c, v₂ ∈ (N c).biUnion id → c = hv) :
    False := by
  -- Helper: any u ∈ {u₁, u₂} and v ∈ {v₁, v₂} have {u, v} ∈ remEdges L N
  have hge8_T : ∀ z ∈ tightSet L N, 8 ≤ deg2 L z := fun z hz => by
    have := remDeg_add_hits L c3 hN z; have := (𝒜.mp                 hz).2; omega
  obtain ⟨bu₁, hbu₁L3, hu₁b, hbu₁_s, hbu₁_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 (hge8_T u₁ hu₁T)
  obtain ⟨bu₂, hbu₂L3, hu₂b, hbu₂_s, hbu₂_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 (hge8_T u₂ hu₂T)
  obtain ⟨bv₁, hbv₁L3, hv₁b, hbv₁_s, hbv₁_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 (hge8_T v₁ hv₁T)
  obtain ⟨bv₂, hbv₂L3, hv₂b, hbv₂_s, hbv₂_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 (hge8_T v₂ hv₂T)
  have hbu₁3 : bu₁.card = 3 := by
    have := remDeg_add_hits L c3 hN u₁
    have h1 : 1 ≤ hits N u₁ := 𝒶.mpr               ⟨hu, 𝒜.mpr                 ⟨𝒪               _, hu₁h⟩⟩
    have := (𝒜.mp                 hu₁T).2
    have := deg2_le_9 L hsize hlin hcov hw12 u₁
    omega
  have hu_c_not : ∀ (z : Fin 12), z ∈ tightSet L N → z ∈ supp L c3 cu → ∀ c, c ≠ cu → z ∉ supp L c3 c := by
    intro z hzT hzc c hc hmem
    obtain ⟨c0, _, huq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T z hzT)
    exact hc ((huq c hmem).trans (huq cu hzc).symm)
  have hpair_uv : ∀ u ∈ ({u₁, u₂} : Finset (Fin 12)), ∀ v ∈ ({v₁, v₂} : Finset (Fin 12)),
      u ≠ v ∧ ({u, v} : Finset (Fin 12)) ∈ remEdges L N := by
    intro u huM v hvM
    have huc : u ∈ supp L c3 cu := by simp at huM; rcases huM with rfl | rfl <;> assumption
    have hvc : v ∈ supp L c3 cv := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have huT : u ∈ tightSet L N := by simp at huM; rcases huM with rfl | rfl <;> assumption
    have hvT : v ∈ tightSet L N := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hne : u ≠ v := fun h => hu_c_not u huT huc cv hcu_cv.symm (h ▸ hvc)
    obtain ⟨bu, hbuL3, hub, _, hbu_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 (hge8_T u huT)
    obtain ⟨bv, hbvL3, hvb, _, hbv_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 (hge8_T v hvT)
    have hbne : bu ≠ bv := by
      intro h; subst h
      obtain ⟨_, _, hq1⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u huT)
      obtain ⟨_, _, hq2⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T v hvT)
      have h1 : c3 ⟨bu, hbuL3⟩ = cu := (hq1 _ ((mem_supp_iff L c3 _ u).mpr ⟨bu, hbuL3, hub, rfl⟩)).trans (hq1 cu huc).symm
      have h2 : c3 ⟨bu, hbuL3⟩ = cv := (hq2 _ ((mem_supp_iff L c3 _ v).mpr ⟨bu, hbuL3, hvb, rfl⟩)).trans (hq2 cv hvc).symm
      exact hcu_cv (h1.symm.trans h2)
    have heL2 := E19H3R1Analytic.pair_mem_L2_of_unique_diff_block L hsize hcov hne hbne hbu_u hbv_u
    have heNotU : ({u, v} : Finset (Fin 12)) ∉ 𝒯.biUnion           N := by
      intro hm; obtain ⟨c, _, hec⟩ := 𝒞.mp                  hm
      have h1 : c = hu := by
        simp only [𝒩                , 𝒥                   ] at huM
        rcases huM with rfl | rfl
        · exact hu₁hu c (𝒞.mpr                  ⟨{u, v}, hec, by simp⟩)
        · exact hu₂hu c (𝒞.mpr                  ⟨{u, v}, hec, by simp⟩)
      have h2 : c = hv := by
        simp only [𝒩                , 𝒥                   ] at hvM
        rcases hvM with rfl | rfl
        · exact hv₁hu c (𝒞.mpr                  ⟨{u, v}, hec, by simp⟩)
        · exact hv₂hu c (𝒞.mpr                  ⟨{u, v}, hec, by simp⟩)
      exact hhu_hv (h1.symm.trans h2)
    exact ⟨hne, 𝒢.mpr                ⟨heL2, heNotU⟩⟩
  -- Extract edges {v₁, w3} and {v₂, w4} in N hv
  have hpartner : ∀ v, v ∈ (N hv).biUnion id → ∃ w, v ≠ w ∧ ({v, w} : Finset (Fin 12)) ∈ N hv := by
    intro v hv_in
    obtain ⟨e, he, hve⟩ := 𝒞.mp                  hv_in
    obtain ⟨x, y, hxy, rfl⟩ := 𝓌.mp                  (𝒜.mp                 (hN.1 hv he)).2
    simp only [id_eq, 𝒩                , 𝒥                   ] at hve
    rcases hve with rfl | rfl
    · exact ⟨y, hxy, he⟩
    · exact ⟨x, hxy.symm, 𝓆                x v ▸ he⟩
  obtain ⟨w3, hv1w3, he3⟩ := hpartner v₁ hv₁h
  obtain ⟨w4, hv2w4, he4⟩ := hpartner v₂ hv₂h
  have hu₁NotHv : u₁ ∉ (N hv).biUnion id := fun h => hhu_hv (hu₁hu hv h).symm
  have hu₂NotHv : u₂ ∉ (N hv).biUnion id := fun h => hhu_hv (hu₂hu hv h).symm
  have hu₁NotShv : u₁ ∉ supp L c3 hv := hu_c_not u₁ hu₁T hu₁c hv hcu_hv.symm
  have hu₂NotShv : u₂ ∉ supp L c3 hv := hu_c_not u₂ hu₂T hu₂c hv hcu_hv.symm
  -- First rule out {v₁, v₂} ∈ N hv (by valid4Match_replace_two!)
  have hno_v1v2 : ({v₁, v₂} : Finset (Fin 12)) ∉ N hv := by
    intro hmem
    obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_replace_two L c3 hN hv hv12 hu12 hmem
      (hpair_uv u₁ (by simp) v₁ (by simp) |>.2 |> fun h => 𝓆                u₁ v₁ ▸ h)
      (hpair_uv u₂ (by simp) v₂ (by simp) |>.2 |> fun h => 𝓆                u₂ v₂ ▸ h)
      hu₁NotShv hu₂NotShv hu₁NotHv hu₂NotHv
    have hsub : tightSet L N' ⊆ (tightSet L N).erase u₁ := by
      intro z hz
      have h0 := remDeg_add_hits L c3 hN z
      have h1 := remDeg_add_hits L c3 hN'_val z
      have h2 := hhits' z
      have hz8' : remDeg L N' z = 8 := (𝒜.mp                 hz).2
      have hle8 := hN.2.2.2.2 z
      refine 𝒿.mpr                ⟨?_, 𝒜.mpr                 ⟨𝒪               _, ?_⟩⟩
      · intro hzu; subst hzu
        have := (𝒜.mp                 hu₁T).2
        simp only [true_or, if_true] at h2; omega
      · split_ifs at h2 <;> omega
    have hlt : (tightSet L N').card < (tightSet L N).card := by
      have := 𝒱                   hsub; have := 𝒲                         hu₁T; omega
    have := hmin _ hN'_val; omega
  have hw3_ne_w4 : w3 ≠ w4 := by
    intro h; subst h
    have he_ne : ({v₁, w3} : Finset (Fin 12)) ≠ {v₂, w3} := by
      intro heq
      have hv1_in : v₁ ∈ ({v₂, w3} : Finset (Fin 12)) := heq ▸ by simp
      simp only [𝒩                , 𝒥                   ] at hv1_in
      rcases hv1_in with h1 | h1
      · exact hv12 h1
      · exact hv1w3 h1
    exact 𝒦.mp                    (hN.2.2.1 hv {v₁, w3} he3 {v₂, w3} he4 he_ne) (by simp : w3 ∈ {v₁, w3}) (by simp : w3 ∈ {v₂, w3})
  -- Main Claim: for any (v, w) ∈ {(v₁, w3), (v₂, w4)}, w ∈ bu₁ ∩ bu₂ and w ∉ {u₁, u₂}!
  have hclaim : ∀ v ∈ ({v₁, v₂} : Finset (Fin 12)), ∀ w : Fin 12,
      v ≠ w → ({v, w} : Finset (Fin 12)) ∈ N hv → w ∈ bu₁ ∧ w ∈ bu₂ ∧ w ≠ u₁ ∧ w ≠ u₂ := by
    intro v hvM w hvw he_vw
    have hvT : v ∈ tightSet L N := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hvc : v ∈ supp L c3 cv := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hvhu : ∀ c, v ∈ (N c).biUnion id → c = hv := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hw_not_u1 : w ≠ u₁ := fun h => hu₁NotHv (h ▸ 𝒞.mpr                  ⟨{v, w}, he_vw, by simp⟩)
    have hw_not_u2 : w ≠ u₂ := fun h => hu₂NotHv (h ▸ 𝒞.mpr                  ⟨{v, w}, he_vw, by simp⟩)
    have hw_deg_le8 : remDeg L N w ≤ 8 := hN.2.2.2.2 w
    -- Case 1: remDeg L N w ≤ 6 → impossible by valid4Match_replace_one
    have hw_ge7 : 7 ≤ remDeg L N w := by
      by_contra hlt
      obtain ⟨N', _, hN'_val, hdeg', _⟩ := valid4Match_replace_one L c3 hN hv hvw he_vw
        (𝓆                u₁ v ▸ (hpair_uv u₁ (by simp) v hvM).2) hu₁NotShv hu₁NotHv (by omega)
      have hsub : tightSet L N' ⊆ (tightSet L N).erase u₁ := by
        intro z hz
        have hz8' : remDeg L N' z = 8 := (𝒜.mp                 hz).2
        refine 𝒿.mpr                ⟨?_, 𝒜.mpr                 ⟨𝒪               _, ?_⟩⟩
        · intro h; subst h; have := (hdeg' z).1 rfl; have := (𝒜.mp                 hu₁T).2; omega
        · by_cases h1 : z = u₁
          · have := (hdeg' z).1 h1; subst h1; have := (𝒜.mp                 hu₁T).2; omega
          · by_cases h2 : z = w
            · have := (hdeg' z).2.1 h2; subst h2; omega
            · have := (hdeg' z).2.2 h1 h2; omega
      have hlt' : (tightSet L N').card < (tightSet L N).card := by
        have := 𝒱                   hsub; have := 𝒲                         hu₁T; omega
      have := hmin _ hN'_val; omega
    -- Now split remDeg L N w = 8 vs remDeg L N w = 7
    by_cases hw8 : remDeg L N w = 8
    · -- Case 2: w ∈ tightSet L N (so w ∈ V9, unique hit hv)
      have hwT : w ∈ tightSet L N := 𝒜.mpr                 ⟨𝒪               _, hw8⟩
      have hw_ge8 : 8 ≤ deg2 L w := hge8_T w hwT
      have hw_hits1 : hits N w = 1 := by
        have h0 := remDeg_add_hits L c3 hN w
        have h1 : 1 ≤ hits N w := 𝒶.mpr               ⟨hv, 𝒜.mpr                 ⟨𝒪               _, 𝒞.mpr                  ⟨{v, w}, he_vw, by simp⟩⟩⟩
        have h9 : deg2 L w ≤ 9 := deg2_le_9 L hsize hlin hcov hw12 w
        omega
      have hw_huniq : ∀ c, w ∈ (N c).biUnion id → c = hv := by
        obtain ⟨c0, hc0⟩ := 𝓂.mp                  hw_hits1
        have hhv_mem : hv ∈ 𝒯.filter           (fun c : Fin 4 => w ∈ (N c).biUnion id) :=
          𝒜.mpr                 ⟨𝒪               _, 𝒞.mpr                  ⟨{v, w}, he_vw, by simp⟩⟩
        rw [hc0, 𝒥                   ] at hhv_mem
        intro c hc
        have hm : c ∈ 𝒯.filter           (fun c : Fin 4 => w ∈ (N c).biUnion id) :=
          𝒜.mpr                 ⟨𝒪               _, hc⟩
        rw [hc0, 𝒥                   ] at hm
        exact hm.trans hhv_mem.symm
      obtain ⟨cw, hcw_in, hcw_uniq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hw_ge8
      obtain ⟨bw, hbwL3, hwbw, _, hbw_u⟩ := deg_ge8_unique L hsize hlin hcov hw12 hw_ge8
      have hcw_ne_hv : cw ≠ hv := fun h =>
        𝒦.mp                    (hN.2.1 hv {v, w} he_vw) (by simp) (h ▸ hcw_in)
      -- Helper: if w ∉ bu_i, then {u_i, w} ∈ remEdges L N
      have hrem_uw : ∀ (u : Fin 12) (bu : Finset (Fin 12)),
          u ∈ ({u₁, u₂} : Finset (Fin 12)) → bu ∈ L3 L → u ∈ bu →
          (∀ b' ∈ L3 L, u ∈ b' → b' = bu) → w ∉ bu →
          ({u, w} : Finset (Fin 12)) ∈ remEdges L N := by
        intro u bu huM hbuL3 hub hbu_u hwnb
        have hne_uw : u ≠ w := fun h => hwnb (h ▸ hub)
        have heL2 := pair_mem_L2_of_unique_not_mem L hsize hcov hub hwnb hbu_u
        refine 𝒢.mpr                ⟨heL2, fun hm => ?_⟩
        obtain ⟨c, _, hec⟩ := 𝒞.mp                  hm
        have h1 : c = hu := by
          simp only [𝒩                , 𝒥                   ] at huM
          rcases huM with rfl | rfl
          · exact hu₁hu c (𝒞.mpr                  ⟨{u, w}, hec, by simp⟩)
          · exact hu₂hu c (𝒞.mpr                  ⟨{u, w}, hec, by simp⟩)
        have h2 : c = hv := hw_huniq c (𝒞.mpr                  ⟨{u, w}, hec, by simp⟩)
        exact hhu_hv (h1.symm.trans h2)
      -- Rule out cw = cv via valid4Match_replace_two!
      by_cases hcw_cv : cw = cv
      · exfalso
        have hwnb2 : w ∉ bu₂ := by
          intro hwb2
          have h1 : c3 ⟨bu₂, hbu₂L3⟩ = cu := by
            obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₂ hu₂T)
            exact (hq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨bu₂, hbu₂L3, hu₂b, rfl⟩)).trans (hq cu hu₂c).symm
          have h2 : c3 ⟨bu₂, hbu₂L3⟩ = cv :=
            (hcw_uniq _ ((mem_supp_iff L c3 _ w).mpr ⟨bu₂, hbu₂L3, hwb2, rfl⟩)).trans hcw_cv
          exact hcu_cv (h1.symm.trans h2)
        have he_u2w := hrem_uw u₂ bu₂ (by simp) hbu₂L3 hu₂b hbu₂_u hwnb2
        obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_replace_two L c3 hN hv hvw hu12 he_vw
          (𝓆                u₁ v ▸ (hpair_uv u₁ (by simp) v hvM).2)
          (𝓆                u₂ w ▸ he_u2w)
          hu₁NotShv hu₂NotShv hu₁NotHv hu₂NotHv
        have hsub : tightSet L N' ⊆ (tightSet L N).erase u₁ := by
          intro z hz
          have h0 := remDeg_add_hits L c3 hN z
          have h1 := remDeg_add_hits L c3 hN'_val z
          have h2 := hhits' z
          have hz8' : remDeg L N' z = 8 := (𝒜.mp                 hz).2
          have hle8 := hN.2.2.2.2 z
          refine 𝒿.mpr                ⟨?_, 𝒜.mpr                 ⟨𝒪               _, ?_⟩⟩
          · intro h; subst h; have := (𝒜.mp                 hu₁T).2; simp only [true_or, if_true] at h2; omega
          · split_ifs at h2 <;> omega
        have hlt' : (tightSet L N').card < (tightSet L N).card := by
          have := 𝒱                   hsub; have := 𝒲                         hu₁T; omega
        have := hmin _ hN'_val; omega
      · -- cw ∈ {cu, hu}: if w ∉ bu_i, {u_i, w} ∈ remEdges contradicts min4_edge_struct!
        have hw_in_both : ∀ (u : Fin 12) (bu : Finset (Fin 12)),
            u ∈ ({u₁, u₂} : Finset (Fin 12)) → bu ∈ L3 L → u ∈ bu →
            (∀ b' ∈ L3 L, u ∈ b' → b' = bu) → w ∈ bu := by
          intro u bu huM hbuL3 hub hbu_u
          by_contra hwnb
          have huT : u ∈ tightSet L N := by simp at huM; rcases huM with rfl | rfl <;> assumption
          have huc : u ∈ supp L c3 cu := by simp at huM; rcases huM with rfl | rfl <;> assumption
          have hne_uw : u ≠ w := fun h => hwnb (h ▸ hub)
          have he_uw := hrem_uw u bu huM hbuL3 hub hbu_u hwnb
          obtain ⟨_, _, cu', hu', cw', hw', hcu', hcw', hhu', hhw', _, _, _, hne1, hne2, hne3, hne4, _⟩ :=
            min4_edge_struct L hsize hlin hcov hw12 c3 hN hmin hne_uw huT hwT he_uw
          obtain ⟨_, _, hqu⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u huT)
          have h1 : cu' = cu := (hqu cu' hcu').trans (hqu cu huc).symm
          have h2 : cw' = cw := hcw_uniq cw' hcw'
          have h3 : hu' = hu := by
            simp at huM; rcases huM with rfl | rfl
            · exact hu₁hu hu' hhu'
            · exact hu₂hu hu' hhu'
          have h4 : hw' = hv := hw_huniq hw' hhw'
          rw [h1] at hne1
          rw [h2] at hne1 hne3
          rw [h3] at hne3
          -- Now cw ≠ cu (hne1), cw ≠ hu (hne3), cw ≠ cv (hcw_cv), cw ≠ hv (hcw_ne_hv): impossible in Fin 4!
          rcases fin4_exhaust cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv cw with rfl | rfl | rfl | rfl
          · exact hne1 rfl
          · exact hne3 rfl
          · exact hcw_cv rfl
          · exact hcw_ne_hv rfl
        exact ⟨hw_in_both u₁ bu₁ (by simp) hbu₁L3 hu₁b hbu₁_u,
               hw_in_both u₂ bu₂ (by simp) hbu₂L3 hu₂b hbu₂_u, hw_not_u1, hw_not_u2⟩
    · -- Case 3: remDeg L N w = 7!
      have hw7 : remDeg L N w = 7 := by omega
      -- For each i ∈ {1, 2}, swap {v, w} ↦ {v, u_i} in N hv; the result N_i is ALSO minimum!
      have hswap_prop : ∀ (ui uj : Fin 12) (buj : Finset (Fin 12)),
          ui ≠ uj →
          ui ∈ ({u₁, u₂} : Finset (Fin 12)) → uj ∈ ({u₁, u₂} : Finset (Fin 12)) →
          buj ∈ L3 L → uj ∈ buj → (∀ b' ∈ L3 L, uj ∈ b' → b' = buj) →
          w ∈ buj ∨ ({uj, w} : Finset (Fin 12)) ∈ N hu := by
        intro ui uj buj hij huiM hujM hbujL3 hujb hbuj_u
        have huiT : ui ∈ tightSet L N := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have hujT : uj ∈ tightSet L N := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have huiNotHv : ui ∉ (N hv).biUnion id := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have huiNotShv : ui ∉ supp L c3 hv := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have hujc : uj ∈ supp L c3 cu := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hujh : uj ∈ (N hu).biUnion id := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hujhu : ∀ c, uj ∈ (N c).biUnion id → c = hu := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hw_not_uj : w ≠ uj := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        obtain ⟨N', hN'eq, hNi_val, hdegi, hvw_rem⟩ := valid4Match_replace_one L c3 hN hv hvw he_vw
          (𝓆                ui v ▸ (hpair_uv ui huiM v hvM).2) huiNotShv huiNotHv (by omega)
        -- tightSet L N_i = insert w ((tightSet L N).erase ui), so |tightSet L N_i| = |tightSet L N|!
        have hTi_eq : tightSet L N' = insert w ((tightSet L N).erase ui) := by
          ext z; simp only [tightSet, 𝒜                , 𝒪              , true_and,
            𝒩                , 𝒿               ]
          by_cases h1 : z = ui
          · subst h1; have := (hdegi z).1 rfl; have := (𝒜.mp                 huiT).2
            have hne : z ≠ w := by
              simp only [𝒩                , 𝒥                   ] at huiM
              rcases huiM with rfl | rfl
              · exact hw_not_u1.symm
              · exact hw_not_u2.symm
            simp [hne]; omega
          · by_cases h2 : z = w
            · subst h2; have := (hdegi z).2.1 rfl; simp; omega
            · have := (hdegi z).2.2 h1 h2; simp [h1, h2, this]
        have hTi_card : (tightSet L N').card = (tightSet L N).card := by
          rw [hTi_eq, 𝒽                            (by
            intro hm; have := (𝒜.mp                 (𝒰                       hm)).2; omega)]
          exact 𝒲                         huiT
        have hNi_min : ∀ N'', Valid4Match L c3 N'' → (tightSet L N').card ≤ (tightSet L N'').card :=
          fun N'' hN'' => hTi_card ▸ hmin N'' hN''
        -- In N', v, w, uj ∈ tightSet L N', and {v, w} ∈ remEdges L N'!
        have hvT' : v ∈ tightSet L N' := by
          rw [hTi_eq]; exact 𝓔                        (𝒿.mpr                ⟨(hpair_uv ui huiM v hvM).1.symm, hvT⟩)
        have hwT' : w ∈ tightSet L N' := by rw [hTi_eq]; exact 𝓚                      _ _
        have hujT' : uj ∈ tightSet L N' := by
          rw [hTi_eq]; exact 𝓔                        (𝒿.mpr                ⟨hij.symm, hujT⟩)
        -- Apply min4_edge_struct to {v, w} ∈ remEdges L N'!
        obtain ⟨_, _, cv', hv', cw', hw', hcv', hcw', hhv', hhw', _, hhw_u,
            _, hne1, hne2, hne3, hne4, _⟩ :=
          min4_edge_struct L hsize hlin hcov hw12 c3 hNi_val hNi_min hvw hvT' hwT' hvw_rem
        -- In N', v still has block color cv and hit color hv!
        have hcv_eq : cv' = cv := by
          obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T v hvT)
          exact (hq cv' hcv').trans (hq cv hvc).symm
        have hhv_eq : hv' = hv := by
          by_cases hc : hv' = hv
          · exact hc
          · rw [hN'eq, 𝒴                     hc] at hhv'
            exact hvhu hv' hhv'
        rw [hcv_eq] at hne1 hne2
        rw [hhv_eq] at hne3 hne4
        -- Therefore {cw', hw'} = {cu, hu}!
        have hpair_w : ({cw', hw'} : Finset (Fin 4)) = {cu, hu} := by
          have hsub4 : ∀ x : Fin 4, x = cu ∨ x = hu ∨ x = cv ∨ x = hv :=
            fin4_exhaust cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv
          have h1 : cw' = cu ∨ cw' = hu := by
            rcases hsub4 cw' with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact (hne1 h.symm).elim
            · exact (hne3 h.symm).elim
          have h2 : hw' = cu ∨ hw' = hu := by
            rcases hsub4 hw' with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact (hne2 h.symm).elim
            · exact (hne4 h.symm).elim
          have hne_wh : cw' ≠ hw' := by
            intro h; subst h
            obtain ⟨e, he, hwe⟩ := 𝒞.mp                  hhw'
            exact 𝒦.mp                    (hNi_val.2.1 cw' e he) hwe hcw'
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact (hne_wh rfl).elim
          · rfl
          · exact 𝓆                cw' hw'
          · exact (hne_wh rfl).elim
        -- In N', uj still has unique hit color hu!
        have hujhu' : ∀ c, uj ∈ (N' c).biUnion id → c = hu := by
          intro c hc; rw [hN'eq] at hc
          by_cases hchv : c = hv
          · rw [hchv, 𝒹                   ] at hc
            obtain ⟨e, he, huje⟩ := 𝒞.mp                  hc
            rcases 𝒩.mp                 he with rfl | he'
            · simp only [id_eq, 𝒩                , 𝒥                   ] at huje
              rcases huje with rfl | rfl
              · exact ((hpair_uv uj hujM uj hvM).1 rfl).elim
              · exact (hij rfl).elim
            · have hujNotHv : uj ∉ (N hv).biUnion id := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
              exact (hujNotHv (𝒞.mpr                  ⟨e, 𝒰                       he', huje⟩)).elim
          · rw [𝒴                     hchv] at hc; exact hujhu c hc
        -- Apply min4_same_pair_same_ch to (w, uj) in N': forces cw' = cu and hw' = hu!
        obtain ⟨hcw_cu, hhw_hu⟩ := min4_same_pair_same_ch L hsize hlin hcov hw12 c3 hNi_val hNi_min
          hwT' hujT' hcw' hhw_u hujc hujhu' hpair_w
        rw [hcw_cu] at hcw'
        -- Now if w ∉ buj and {uj, w} ∉ N hu, then {uj, w} ∈ remEdges L N', contradicting min4_edge_struct!
        by_contra hneither
        push Not at hneither
        have heL2 := pair_mem_L2_of_unique_not_mem L hsize hcov hujb hneither.1 hbuj_u
        have heNotU' : ({uj, w} : Finset (Fin 12)) ∉ 𝒯.biUnion           N' := by
          intro hm; obtain ⟨c, _, hec⟩ := 𝒞.mp                  hm
          have hchu : c = hu := hujhu' c (𝒞.mpr                  ⟨{uj, w}, hec, by simp⟩)
          subst hchu; rw [hN'eq, 𝒴                     hhu_hv] at hec
          exact hneither.2 hec
        obtain ⟨_, _, c1', h1', c2', h2', hc1', hc2', hh1', hh2', _, _, _, hne1', hne2', hne3', hne4', _⟩ :=
          min4_edge_struct L hsize hlin hcov hw12 c3 hNi_val hNi_min hw_not_uj.symm hujT' hwT'
            (𝒢.mpr                ⟨heL2, heNotU'⟩)
        obtain ⟨_, _, hquj⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T uj hujT)
        have hw_ge8' : 8 ≤ deg2 L w := by
          have := remDeg_add_hits L c3 hNi_val w
          have := (𝒜.mp                 hwT').2
          omega
        obtain ⟨_, _, hqw⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hw_ge8'
        have hc1'eq : c1' = cu := (hquj c1' hc1').trans (hquj cu hujc).symm
        have hc2'eq : c2' = cu := (hqw c2' hc2').trans (hqw cu hcw').symm
        exact hne1' (hc1'eq.trans hc2'eq.symm)
      -- Apply hswap_prop in both directions!
      have hdir1 := hswap_prop u₁ u₂ bu₂ hu12 (by simp) (by simp) hbu₂L3 hu₂b hbu₂_u
      have hdir2 := hswap_prop u₂ u₁ bu₁ hu12.symm (by simp) (by simp) hbu₁L3 hu₁b hbu₁_u
      by_cases hbeq : bu₁ = bu₂
      · -- Same block bu₁ = bu₂: w cannot be matched to BOTH u₁ and u₂ in N hu!
        have hw_in : w ∈ bu₁ := by
          rcases hdir2 with h | h1
          · exact h
          · rcases hdir1 with h | h2
            · exact hbeq ▸ h
            · exfalso
              have he_ne : ({u₁, w} : Finset (Fin 12)) ≠ {u₂, w} := by
                intro heq
                have : u₁ ∈ ({u₂, w} : Finset (Fin 12)) := heq ▸ by simp
                simp only [𝒩                , 𝒥                   ] at this
                rcases this with rfl | rfl
                · exact hu12 rfl
                · exact hw_not_u1 rfl
              exact 𝒦.mp                    (hN.2.2.1 hu {u₁, w} h1 {u₂, w} h2 he_ne) (by simp : w ∈ {u₁, w}) (by simp : w ∈ {u₂, w})
        exact ⟨hw_in, hbeq ▸ hw_in, hw_not_u1, hw_not_u2⟩
      · -- Different blocks bu₁ ≠ bu₂ in C_{cu}: {u₁, u₂} ∈ N hu!
        exfalso
        have hu1u2_Nhu : ({u₁, u₂} : Finset (Fin 12)) ∈ N hu := by
          have heL2 := E19H3R1Analytic.pair_mem_L2_of_unique_diff_block L hsize hcov hu12 hbeq hbu₁_u hbu₂_u
          by_contra hnot
          have heNotU : ({u₁, u₂} : Finset (Fin 12)) ∉ 𝒯.biUnion           N := by
            intro hm; obtain ⟨c, _, hec⟩ := 𝒞.mp                  hm
            have hc := hu₁hu c (𝒞.mpr                  ⟨{u₁, u₂}, hec, by simp⟩)
            subst hc; exact hnot hec
          obtain ⟨_, _, c1', _, c2', _, hc1', hc2', _, _, _, _, _, hne1', _, _, _, _⟩ :=
            min4_edge_struct L hsize hlin hcov hw12 c3 hN hmin hu12 hu₁T hu₂T (𝒢.mpr                ⟨heL2, heNotU⟩)
          obtain ⟨_, _, hq1⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₁ hu₁T)
          obtain ⟨_, _, hq2⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₂ hu₂T)
          exact hne1' (((hq1 c1' hc1').trans (hq1 cu hu₁c).symm).trans ((hq2 c2' hc2').trans (hq2 cu hu₂c).symm).symm)
        have hnot1 : ({u₁, w} : Finset (Fin 12)) ∉ N hu := fun h => by
          have hne : ({u₁, w} : Finset (Fin 12)) ≠ {u₁, u₂} := fun heq => by
            have : w ∈ ({u₁, u₂} : Finset (Fin 12)) := heq ▸ by simp
            simp only [𝒩                , 𝒥                   ] at this
            rcases this with rfl | rfl
            · exact hw_not_u1 rfl
            · exact hw_not_u2 rfl
          exact 𝒦.mp                    (hN.2.2.1 hu _ h _ hu1u2_Nhu hne) (by simp : u₁ ∈ {u₁, w}) (by simp : u₁ ∈ {u₁, u₂})
        have hnot2 : ({u₂, w} : Finset (Fin 12)) ∉ N hu := fun h => by
          have hne : ({u₂, w} : Finset (Fin 12)) ≠ {u₁, u₂} := fun heq => by
            have : w ∈ ({u₁, u₂} : Finset (Fin 12)) := heq ▸ by simp
            simp only [𝒩                , 𝒥                   ] at this
            rcases this with rfl | rfl
            · exact hw_not_u1 rfl
            · exact hw_not_u2 rfl
          exact 𝒦.mp                    (hN.2.2.1 hu _ h _ hu1u2_Nhu hne) (by simp : u₂ ∈ {u₂, w}) (by simp : u₂ ∈ {u₁, u₂})
        have hw1 : w ∈ bu₁ := hdir2.resolve_right hnot1
        have hw2 : w ∈ bu₂ := hdir1.resolve_right hnot2
        -- bu₁ and bu₂ are two distinct blocks in C_{cu} sharing w → impossible!
        have hc1' : c3 ⟨bu₁, hbu₁L3⟩ = cu := by
          obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₁ hu₁T)
          exact (hq _ ((mem_supp_iff L c3 _ u₁).mpr ⟨bu₁, hbu₁L3, hu₁b, rfl⟩)).trans (hq cu hu₁c).symm
        have hc2' : c3 ⟨bu₂, hbu₂L3⟩ = cu := by
          obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₂ hu₂T)
          exact (hq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨bu₂, hbu₂L3, hu₂b, rfl⟩)).trans (hq cu hu₂c).symm
        have hdisj := disjoint_of_same_color L c3 hc3 (fun h => hbeq (Subtype.mk.inj h)) (hc1'.trans hc2'.symm)
        exact 𝒦.mp                    hdisj hw1 hw2
  -- Apply hclaim to both (v₁, w3) and (v₂, w4) → 4 distinct vertices in bu₁ (card 3)!
  obtain ⟨hw3_b1, hw3_b2, hw3_u1, hw3_u2⟩ := hclaim v₁ (by simp) w3 hv1w3 he3
  obtain ⟨hw4_b1, _, hw4_u1, hw4_u2⟩ := hclaim v₂ (by simp) w4 hv2w4 he4
  have hbu_eq : bu₁ = bu₂ := by
    by_contra hbeq
    have hc1' : c3 ⟨bu₁, hbu₁L3⟩ = cu := by
      obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₁ hu₁T)
      exact (hq _ ((mem_supp_iff L c3 _ u₁).mpr ⟨bu₁, hbu₁L3, hu₁b, rfl⟩)).trans (hq cu hu₁c).symm
    have hc2' : c3 ⟨bu₂, hbu₂L3⟩ = cu := by
      obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (hge8_T u₂ hu₂T)
      exact (hq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨bu₂, hbu₂L3, hu₂b, rfl⟩)).trans (hq cu hu₂c).symm
    have hdisj := disjoint_of_same_color L c3 hc3 (fun h => hbeq (Subtype.mk.inj h)) (hc1'.trans hc2'.symm)
    exact 𝒦.mp                    hdisj hw3_b1 hw3_b2
  have hu₂b1 : u₂ ∈ bu₁ := hbu_eq ▸ hu₂b
  let Q : Finset (Fin 12) := {u₁, u₂, w3, w4}
  have hQsub : Q ⊆ bu₁ := by
    intro z hz; simp only [Q, 𝒩                , 𝒥                   ] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : Q.card = 4 := by
    dsimp [Q]
    rw [𝒽                            (by simp [hu12, hw3_u1.symm, hw4_u1.symm]),
      𝒽                            (by simp [hw3_u2.symm, hw4_u2.symm]),
      𝒽                            (by simp [hw3_ne_w4]), 𝓁                    ]
  have := 𝒱                   hQsub
  omega

/-- **Minimum-Tight-Set Acyclicity Theorem for `k = 4`**:
Any 4-matching cover of `V_9` (even without edge-disjointness!) implies `L` is `12`-colorable. -/
private theorem color_of_v9_cover_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 4 → Finset (Finset (Fin 12)))
    (hN0_L2 : ∀ c, N0 c ⊆ L2 L)
    (hN0_S : ∀ c, ∀ e ∈ N0 c, Disjoint e (supp L c3 c))
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_cov : ∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N0 c).biUnion id) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  -- Deduplicate N0 into a Valid4Match N1
  let N1 : Fin 4 → Finset (Finset (Fin 12)) := fun c =>
    N0 c \ (𝒯.filter           fun j : Fin 4 => j.1 < c.1).biUnion N0
  have hU_eq : 𝒯.biUnion           N1 = 𝒯.biUnion           N0 := by
    ext e; simp only [𝒞                 , 𝒪              , true_and]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, (𝒢.mp                hc).1⟩
    · rintro ⟨c, hc⟩
      have hex : ∃ m : ℕ, ∃ hm : m < 4, e ∈ N0 ⟨m, hm⟩ := ⟨c.1, c.2, hc⟩
      let m := Nat.find hex
      obtain ⟨hm, he_m⟩ := 𝓭             hex
      refine ⟨⟨m, hm⟩, 𝒢.mpr                ⟨he_m, fun hprev => ?_⟩⟩
      obtain ⟨j, hjf, hej⟩ := 𝒞.mp                  hprev
      have hlt : j.1 < m := (𝒜.mp                 hjf).2
      exact Nat.find_min hex hlt ⟨j.2, hej⟩
  have hN1_valid : Valid4Match L c3 N1 := by
    refine ⟨fun c => 𝓈.trans                   (hN0_L2 c),
      fun c e he => hN0_S c e (𝒢.mp                he).1,
      fun c e₁ he₁ e₂ he₂ hne => hN0_match c e₁ (𝒢.mp                he₁).1 e₂ (𝒢.mp                he₂).1 hne,
      fun c₁ c₂ hne => ?_, fun v => ?_⟩
    · rw [𝒦                   ]; intro e he1 he2
      by_cases hlt : c₁.1 < c₂.1
      · exact (𝒢.mp                he2).2 (𝒞.mpr                  ⟨c₁, 𝒜.mpr                 ⟨𝒪               _, hlt⟩, (𝒢.mp                he1).1⟩)
      · have hgt : c₂.1 < c₁.1 := by have : c₁.1 ≠ c₂.1 := fun h => hne (Fin.ext h); omega
        exact (𝒢.mp                he1).2 (𝒞.mpr                  ⟨c₂, 𝒜.mpr                 ⟨𝒪               _, hgt⟩, (𝒢.mp                he2).1⟩)
    · dsimp only [remDeg]; rw [hU_eq]
      have hle9 : deg2 L v ≤ 9 := deg2_le_9 L hsize hlin hcov hw12 v
      by_cases hv9 : deg2 L v = 9
      · obtain ⟨c, hvc⟩ := hN0_cov v (𝒜.mpr                 ⟨𝒪               _, hv9⟩)
        obtain ⟨e, hec, hve⟩ := 𝒞.mp                  hvc
        have he2 := 𝒜.mp                 (hN0_L2 c hec)
        have hlt : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N0).card < deg2 L v := by
          apply 𝓺                  
          rw [𝓳                           ]
          refine ⟨𝓈                  , fun heq => ?_⟩
          have hm : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N0 := by
            rw [heq]; exact 𝒜.mpr                 ⟨he2.1, he2.2, hve⟩
          exact (𝒢.mp                hm).2 (𝒞.mpr                  ⟨c, 𝒪               _, hec⟩)
        omega
      · have hle := 𝒱                   (𝓈                   (s := L.filter fun e => e.card = 2 ∧ v ∈ e) (t := 𝒯.biUnion           N0))
        change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ 𝒯.biUnion           N0).card ≤ deg2 L v at hle
        omega
  -- Choose N minimizing (tightSet L N).card via Nat.find!
  have hex_min : ∃ m : ℕ, ∃ N, Valid4Match L c3 N ∧ (tightSet L N).card = m :=
    ⟨(tightSet L N1).card, N1, hN1_valid, rfl⟩
  obtain ⟨N, hN_valid, hN_card⟩ := 𝓭             hex_min
  have hN_min : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card :=
    fun N' hN' => hN_card ▸ Nat.find_min' hex_min ⟨N', hN', rfl⟩
  -- Apply color_of_match_absorb_fournier_12 with k = 4!
  refine E19H3R1Analytic.color_of_match_absorb_fournier_12 L hsize 4 (by omega) c3 N hc3
    hN_valid.2.2.1 (fun A e he => ?_) (fun v => by have h := hN_valid.2.2.2.2 v; dsimp only [remDeg] at h; omega) (fun B hB hBne => ?_)
  · rw [𝒦                   ]; intro z hzA hze
    exact 𝒦.mp                    (hN_valid.2.1 (c3 A) e he) hze ((mem_supp_iff L c3 _ z).mpr ⟨A.1, A.2, hzA, rfl⟩)
  · -- Prove tightSet L N is acyclic (Lemma 5)!
    have hB_T : B ⊆ tightSet L N := fun v hv =>
      𝒜.mpr                 ⟨𝒪               _, by have h := (𝒜.mp                 (hB hv)).2; dsimp only [remDeg]; omega⟩
    by_cases hdeg0 : ∃ x ∈ B, ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card = 0
    · obtain ⟨x, hxB, h0⟩ := hdeg0; exact ⟨x, hxB, by dsimp only [remEdges, L2] at h0; omega⟩
    · -- Every x ∈ B has at least 1 incident edge in remEdges L N inside B!
      push Not at hdeg0
      obtain ⟨u0, hu0B⟩ := hBne
      obtain ⟨e0, he0⟩ := 𝒶.mp               (𝓬                  (hdeg0 u0 hu0B))
      obtain ⟨he0_rem, hu0_e0, he0_B⟩ := 𝒜.mp                 he0
      obtain ⟨a, b, hab, rfl⟩ := 𝓌.mp                  (𝒜.mp                 (𝒢.mp                he0_rem).1).2
      have haB : a ∈ B := he0_B (by simp)
      have hbB : b ∈ B := he0_B (by simp)
      obtain ⟨_, _, cu, hu, cv, hv, hac, hbc, hah, hbh, hahu, hbhu,
          hcu_hu, hcu_cv, hcu_hv, hhu_cv, hhu_hv, hcv_hv⟩ :=
        min4_edge_struct L hsize hlin hcov hw12 c3 hN_valid hN_min hab (hB_T haB) (hB_T hbB) he0_rem
      set AB := B.filter fun x => ∃ (cx hx : Fin 4),
        x ∈ supp L c3 cx ∧ (∀ c, x ∈ (N c).biUnion id → c = hx) ∧ ({cx, hx} : Finset (Fin 4)) = {cu, hu}
      set CB := B.filter fun y => ∃ (cy hy : Fin 4),
        y ∈ supp L c3 cy ∧ (∀ c, y ∈ (N c).biUnion id → c = hy) ∧ ({cy, hy} : Finset (Fin 4)) = {cv, hv}
      have ha_AB : a ∈ AB := 𝒜.mpr                 ⟨haB, cu, hu, hac, hahu, rfl⟩
      have hb_CB : b ∈ CB := 𝒜.mpr                 ⟨hbB, cv, hv, hbc, hbhu, rfl⟩
      -- By min4_no_K22, cannot have both 2 ≤ AB.card and 2 ≤ CB.card!
      have hnot_both : ¬ (2 ≤ AB.card ∧ 2 ≤ CB.card) := by
        rintro ⟨hAB2, hCB2⟩
        obtain ⟨a2, ha2'⟩ := 𝒶.mp               (by have := 𝒲                         ha_AB; omega : 0 < (AB.erase a).card)
        obtain ⟨b2, hb2'⟩ := 𝒶.mp               (by have := 𝒲                         hb_CB; omega : 0 < (CB.erase b).card)
        have ha2_AB : a2 ∈ AB := 𝒰                       ha2'
        have hb2_CB : b2 ∈ CB := 𝒰                       hb2'
        have ha12 : a ≠ a2 := (𝒷                      ha2').symm
        have hb12 : b ≠ b2 := (𝒷                      hb2').symm
        obtain ⟨ha2B, ca2, ha2, hca2, hha2u, hpa2⟩ := 𝒜.mp                 ha2_AB
        obtain ⟨hb2B, cb2, hb2, hcb2, hhb2u, hpb2⟩ := 𝒜.mp                 hb2_CB
        obtain ⟨hca2_eq, hha2_eq⟩ := min4_same_pair_same_ch L hsize hlin hcov hw12 c3 hN_valid hN_min
          (hB_T ha2B) (hB_T haB) hca2 hha2u hac hahu hpa2
        obtain ⟨hcb2_eq, hhb2_eq⟩ := min4_same_pair_same_ch L hsize hlin hcov hw12 c3 hN_valid hN_min
          (hB_T hb2B) (hB_T hbB) hcb2 hhb2u hbc hbhu hpb2
        rw [hca2_eq] at hca2
        rw [hha2_eq] at hha2u
        rw [hcb2_eq] at hcb2
        rw [hhb2_eq] at hhb2u
        -- Need a2 ∈ (N hu).biUnion id and b2 ∈ (N hv).biUnion id (from hdeg0: each has an incident edge in B!)
        have hhit_ex : ∀ x ∈ B, ∃ c : Fin 4, x ∈ (N c).biUnion id := by
          intro x hxB
          obtain ⟨ex, hex⟩ := 𝒶.mp               (𝓬                  (hdeg0 x hxB))
          obtain ⟨hex_rem, hxex, hex_B⟩ := 𝒜.mp                 hex
          obtain ⟨p, q, hpq, rfl⟩ := 𝓌.mp                  (𝒜.mp                 (𝒢.mp                hex_rem).1).2
          obtain ⟨_, _, _, hp_h, _, hq_h, _, _, hp_in, hq_in, _⟩ :=
            min4_edge_struct L hsize hlin hcov hw12 c3 hN_valid hN_min hpq (hB_T (hex_B (by simp))) (hB_T (hex_B (by simp))) hex_rem
          simp only [𝒩                , 𝒥                   ] at hxex
          rcases hxex with rfl | rfl
          · exact ⟨hp_h, hp_in⟩
          · exact ⟨hq_h, hq_in⟩
        obtain ⟨c_a2, hca2_in⟩ := hhit_ex a2 ha2B
        obtain ⟨c_b2, hcb2_in⟩ := hhit_ex b2 hb2B
        have ha2_in : a2 ∈ (N hu).biUnion id := (hha2u c_a2 hca2_in) ▸ hca2_in
        have hb2_in : b2 ∈ (N hv).biUnion id := (hhb2u c_b2 hcb2_in) ▸ hcb2_in
        exact min4_no_K22 L hsize hlin hcov hw12 c3 hc3 hN_valid hN_min
          hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv ha12 hb12
          (hB_T haB) (hB_T ha2B) (hB_T hbB) (hB_T hb2B)
          hac hca2 hbc hcb2 hah ha2_in hbh hb2_in hahu hha2u hbhu hhb2u
      -- Either CB = {b} (so a has degree ≤ 1 in B) or AB = {a} (so b has degree ≤ 1 in B)!
      have hdisj_compl : ∀ (c1 h1 c2 h2 : Fin 4),
          c1 ≠ h1 → c1 ≠ c2 → c1 ≠ h2 → h1 ≠ c2 → h1 ≠ h2 → c2 ≠ h2 →
          ∀ (x y : Fin 4), x ≠ y →
          x ≠ c1 → x ≠ h1 → y ≠ c1 → y ≠ h1 →
          ({x, y} : Finset (Fin 4)) = {c2, h2} := by
        intro c1 h1 c2 h2 h12 h13 h14 h23 h24 h34 x y hxy hx1 hx2 hy1 hy2
        have hsub4 : ∀ z : Fin 4, z = c1 ∨ z = h1 ∨ z = c2 ∨ z = h2 :=
          fin4_exhaust c1 h1 c2 h2 h12 h13 h14 h23 h24 h34
        rcases hsub4 x with rfl | rfl | rfl | rfl
        · exact (hx1 rfl).elim
        · exact (hx2 rfl).elim
        · rcases hsub4 y with rfl | rfl | rfl | rfl
          · exact (hy1 rfl).elim
          · exact (hy2 rfl).elim
          · exact (hxy rfl).elim
          · rfl
        · rcases hsub4 y with rfl | rfl | rfl | rfl
          · exact (hy1 rfl).elim
          · exact (hy2 rfl).elim
          · exact 𝓆                x y
          · exact (hxy rfl).elim
      by_cases hCB1 : CB.card ≤ 1
      · refine ⟨a, haB, ?_⟩
        have hCB_eq : CB = {b} := by
          obtain ⟨y, hy⟩ := 𝓂.mp                  (by have := 𝒶.mpr               ⟨b, hb_CB⟩; omega : CB.card = 1)
          have hbm : b ∈ ({y} : Finset (Fin 12)) := hy ▸ hb_CB
          rw [hy, 𝒥.mp                    hbm]
        have hsub : ((remEdges L N).filter fun e => a ∈ e ∧ e ⊆ B) ⊆ {({a, b} : Finset (Fin 12))} := by
          intro e he
          obtain ⟨he_rem, hae, heB⟩ := 𝒜.mp                 he
          obtain ⟨p, q, hpq, rfl⟩ := 𝓌.mp                  (𝒜.mp                 (𝒢.mp                he_rem).1).2
          have hpB : p ∈ B := heB (by simp)
          have hqB : q ∈ B := heB (by simp)
          obtain ⟨_, _, cp, hp, cq, hq, hpc, hqc, hph, hqh, hphu, hqhu,
              hcp_hp, hcp_cq, hcp_hq, hhp_cq, hhp_hq, hcq_hq⟩ :=
            min4_edge_struct L hsize hlin hcov hw12 c3 hN_valid hN_min hpq (hB_T hpB) (hB_T hqB) he_rem
          simp only [𝒩                , 𝒥                   ] at hae ⊢
          rcases hae with rfl | rfl
          · have hp_ge8 : 8 ≤ deg2 L a := by
              have := remDeg_add_hits L c3 hN_valid a; have := (𝒜.mp                 (hB_T hpB)).2; omega
            have hcp_eq : cp = cu := by
              obtain ⟨_, _, hqu⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hp_ge8
              exact (hqu cp hpc).trans (hqu cu hac).symm
            have hhp_eq : hp = hu := hahu hp hph
            rw [hcp_eq] at hcp_cq hcp_hq
            rw [hhp_eq] at hhp_cq hhp_hq
            have hqCB : q ∈ CB := 𝒜.mpr                 ⟨hqB, cq, hq, hqc, hqhu,
              hdisj_compl cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv cq hq hcq_hq hcp_cq.symm hhp_cq.symm hcp_hq.symm hhp_hq.symm⟩
            rw [hCB_eq, 𝒥                   ] at hqCB
            rw [hqCB]
          · have hq_ge8 : 8 ≤ deg2 L a := by
              have := remDeg_add_hits L c3 hN_valid a; have := (𝒜.mp                 (hB_T hqB)).2; omega
            have hcq_eq : cq = cu := by
              obtain ⟨_, _, hqu⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hq_ge8
              exact (hqu cq hqc).trans (hqu cu hac).symm
            have hhq_eq : hq = hu := hahu hq hqh
            rw [hcq_eq] at hcp_cq hhp_cq
            rw [hhq_eq] at hcp_hq hhp_hq
            have hpCB : p ∈ CB := 𝒜.mpr                 ⟨hpB, cp, hp, hpc, hphu,
              hdisj_compl cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv cp hp hcp_hp hcp_cq hcp_hq hhp_cq hhp_hq⟩
            rw [hCB_eq, 𝒥                   ] at hpCB
            rw [hpCB]; exact 𝓆                b a
        exact (𝒱                   hsub).trans (by simp)
      · have hAB1 : AB.card ≤ 1 := by omega
        refine ⟨b, hbB, ?_⟩
        have hAB_eq : AB = {a} := by
          obtain ⟨x, hx⟩ := 𝓂.mp                  (by have := 𝒶.mpr               ⟨a, ha_AB⟩; omega : AB.card = 1)
          have ham : a ∈ ({x} : Finset (Fin 12)) := hx ▸ ha_AB
          rw [hx, 𝒥.mp                    ham]
        have hsub : ((remEdges L N).filter fun e => b ∈ e ∧ e ⊆ B) ⊆ {({a, b} : Finset (Fin 12))} := by
          intro e he
          obtain ⟨he_rem, hbe, heB⟩ := 𝒜.mp                 he
          obtain ⟨p, q, hpq, rfl⟩ := 𝓌.mp                  (𝒜.mp                 (𝒢.mp                he_rem).1).2
          have hpB : p ∈ B := heB (by simp)
          have hqB : q ∈ B := heB (by simp)
          obtain ⟨_, _, cp, hp, cq, hq, hpc, hqc, hph, hqh, hphu, hqhu,
              hcp_hp, hcp_cq, hcp_hq, hhp_cq, hhp_hq, hcq_hq⟩ :=
            min4_edge_struct L hsize hlin hcov hw12 c3 hN_valid hN_min hpq (hB_T hpB) (hB_T hqB) he_rem
          simp only [𝒩                , 𝒥                   ] at hbe ⊢
          rcases hbe with rfl | rfl
          · have hp_ge8 : 8 ≤ deg2 L b := by
              have := remDeg_add_hits L c3 hN_valid b; have := (𝒜.mp                 (hB_T hpB)).2; omega
            have hcp_eq : cp = cv := by
              obtain ⟨_, _, hqu⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hp_ge8
              exact (hqu cp hpc).trans (hqu cv hbc).symm
            have hhp_eq : hp = hv := hbhu hp hph
            rw [hcp_eq] at hcp_cq hcp_hq
            rw [hhp_eq] at hhp_cq hhp_hq
            have hqAB : q ∈ AB := 𝒜.mpr                 ⟨hqB, cq, hq, hqc, hqhu,
              hdisj_compl cv hv cu hu hcv_hv hcu_cv.symm hhu_cv.symm hcu_hv.symm hhu_hv.symm hcu_hu cq hq hcq_hq hcp_cq.symm hhp_cq.symm hcp_hq.symm hhp_hq.symm⟩
            rw [hAB_eq, 𝒥                   ] at hqAB
            rw [hqAB]; exact 𝓆                b a
          · have hq_ge8 : 8 ≤ deg2 L b := by
              have := remDeg_add_hits L c3 hN_valid b; have := (𝒜.mp                 (hB_T hqB)).2; omega
            have hcq_eq : cq = cv := by
              obtain ⟨_, _, hqu⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 hq_ge8
              exact (hqu cq hqc).trans (hqu cv hbc).symm
            have hhq_eq : hq = hv := hbhu hq hqh
            rw [hcq_eq] at hcp_cq hhp_cq
            rw [hhq_eq] at hcp_hq hhp_hq
            have hpAB : p ∈ AB := 𝒜.mpr                 ⟨hpB, cp, hp, hpc, hphu,
              hdisj_compl cv hv cu hu hcv_hv hcu_cv.symm hhu_cv.symm hcu_hv.symm hhu_hv.symm hcu_hu cp hp hcp_hp hcp_cq hcp_hq hhp_cq hhp_hq⟩
            rw [hAB_eq, 𝒥                   ] at hpAB
            rw [hpAB]
        exact (𝒱                   hsub).trans (by simp)

/- ### Part 5: Regime 2 `V_9`-Covering Lemmas (2a and 2b) -/

/-- Any independent set `R ⊆ V_9` in `L_2` lies inside a single `3`-block of `L_{≥3}`. -/
private lemma indep_v9_in_single_block (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {R : Finset (Fin 12)} (hR9 : R ⊆ V9 L)
    (hRind : ∀ e ∈ L2 L, ¬ (e ⊆ R)) (hRne : R.Nonempty) :
    ∃ B ∈ L3 L, B.card = 3 ∧ R ⊆ B := by
  obtain ⟨r0, hr0⟩ := hRne
  have hdeg9 : deg2 L r0 = 9 := (𝒜.mp                 (hR9 hr0)).2
  obtain ⟨B, hBL3, hr0B, hBsum, hBuniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L r0)
  refine ⟨B, hBL3, by omega, fun z hz => ?_⟩
  by_contra hzNot
  have heL2 := pair_mem_L2_of_unique_not_mem L hsize hcov hr0B hzNot hBuniq
  exact hRind {r0, z} heL2 (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)

/-- Helper: match `R` (`|R| ≤ |F|`, `R ⊆ Bv ∩ V9`, `F ⊆ freeSet c \ Bv`) into `F` in color `c`. -/
private lemma matching_from_v9_block (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (c3 : ↑(L3 L) → Fin 4)
    {Bv R F : Finset (Fin 12)} {c : Fin 4}
    (hBvL3 : Bv ∈ L3 L) (hR_Bv : R ⊆ Bv) (hR_V9 : R ⊆ V9 L)
    (hc_ne : c ≠ c3 ⟨Bv, hBvL3⟩)
    (hF_sub : F ⊆ freeSet L c3 c \ Bv) (hle : R.card ≤ F.card) :
    ∃ M : Finset (Finset (Fin 12)),
      M ⊆ L2 L ∧
      (∀ e ∈ M, Disjoint e (supp L c3 c)) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      R ⊆ M.biUnion id ∧
      M.biUnion id ⊆ R ∪ F := by
  have hdisj : Disjoint R F := by
    rw [𝒦                   ]; intro z hzR hzF
    exact (𝒢.mp                (hF_sub hzF)).2 (hR_Bv hzR)
  obtain ⟨M, hML2, hMep, hMdisj, hMcov, _⟩ :=
    bipartite_matching_prioritize (L2 L) R.card R F ∅ rfl hdisj (𝓇                   _) hle
      (fun a ha b hb => pair_mem_L2_of_v9_not_mem L hsize hlin hcov hw12 (hR_V9 ha) hBvL3 (hR_Bv ha)
        (𝒢.mp                (hF_sub hb)).2)
  refine ⟨M, hML2, fun e he => ?_, hMdisj, hMcov, fun z hz => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hMep e he
    rw [𝒦                   ]; intro z hze hzS
    simp only [𝒩                , 𝒥                   ] at hze
    rcases hze with rfl | rfl
    · have ha9 : deg2 L z = 9 := (𝒜.mp                 (hR_V9 ha)).2
      obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L z)
      have hc0 := hq (c3 ⟨Bv, hBvL3⟩) ((mem_supp_iff L c3 _ z).mpr ⟨Bv, hBvL3, hR_Bv ha, rfl⟩)
      exact hc_ne ((hq c hzS).trans hc0.symm)
    · exact (𝒢.mp                (𝒢.mp                (hF_sub hb)).1).2 hzS
  · obtain ⟨e, he, hze⟩ := 𝒞.mp                  hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hMep e he
    simp only [id_eq, 𝒩                , 𝒥                   ] at hze
    rcases hze with rfl | rfl
    · exact 𝓑                     _ ha
    · exact 𝓉                      _ hb

/-- **Regime 2a (`V_9`-covering when some `v ∈ V_9` has exactly `1` blocked color)**:
Constructs 4 matchings `N : Fin 4 → Finset (Finset (Fin 12))` covering `V_9`. -/
private theorem exists_v9_cover_regime2a (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hex4 : ∃ b ∈ L, 4 ≤ b.card)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {v0 : Fin 12} (hv09 : v0 ∈ V9 L)
    {Bv : Finset (Fin 12)} (hBvL3 : Bv ∈ L3 L) (hv0Bv : v0 ∈ Bv) (hBv3 : Bv.card = 3)
    {cb : Fin 4} (hcb : cb ≠ c3 ⟨Bv, hBvL3⟩)
    (hblk : 𝒯           \ Bv ⊆ supp L c3 cb)
    (hnot_r1 : ∀ c : Fin 4, c ≠ c3 ⟨Bv, hBvL3⟩ → c ≠ cb → ¬ (𝒯           \ Bv ⊆ supp L c3 c)) :
    ∃ N : Fin 4 → Finset (Finset (Fin 12)),
      (∀ c, N c ⊆ L2 L) ∧
      (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N c).biUnion id) := by
  set cstar : Fin 4 := c3 ⟨Bv, hBvL3⟩
  -- Pick the two other colors cx ≠ cy in Fin 4 \ {cstar, cb}
  have hxy_ex : ∃ cx cy : Fin 4, cx ≠ cstar ∧ cx ≠ cb ∧ cy ≠ cstar ∧ cy ≠ cb ∧ cx ≠ cy := by
    set R := (𝒯           : Finset (Fin 4)) \ {cstar, cb}
    have hRcard : R.card = 2 := by
      rw [𝒻                           (𝓐                  _), 𝓏               , 𝓎               ,
        𝓀                hcb.symm]
    obtain ⟨cx, cy, hxy, hReq⟩ := 𝓌.mp                  hRcard
    have hcx : cx ∈ R := by rw [hReq]; simp
    have hcy : cy ∈ R := by rw [hReq]; simp
    simp only [R, 𝒢               , 𝒪              , true_and, 𝒩                ,
      𝒥                   , not_or] at hcx hcy
    exact ⟨cx, cy, hcx.1, hcx.2, hcy.1, hcy.2, hxy⟩
  obtain ⟨cx, cy, hcx_s, hcx_b, hcy_s, hcy_b, hcx_y⟩ := hxy_ex
  set A : Finset (Fin 12) := Bv ∩ V9 L
  have hA_pos : 1 ≤ A.card := 𝒶.mpr               ⟨v0, 𝒬.mpr                ⟨hv0Bv, hv09⟩⟩
  have hA_le2 : A.card ≤ 2 := by
    have hle3 : A.card ≤ 3 := (𝒱                   𝓋                       ).trans (by omega)
    by_contra hgt
    have heq : A = Bv := 𝒵                              𝓋                        (by omega)
    exact no_blocked_of_full_v9_triple L hsize hlin hcov hex4 hw12 hno3 c3 hc3 hBvL3 hBv3
      (heq ▸ 𝓒                        ) cb hcb hblk
  -- Every v ∈ D := V9 \ Bv lies in S cb (hence outside S cstar, S cx, S cy)
  set D : Finset (Fin 12) := V9 L \ Bv
  have hD_cb : ∀ v ∈ D, v ∈ supp L c3 cb := fun v hv =>
    hblk (𝒢.mpr                ⟨𝒪               _, (𝒢.mp                hv).2⟩)
  have hD_not_c : ∀ c : Fin 4, c ≠ cb → ∀ v ∈ D, v ∉ supp L c3 c := by
    intro c hc v hv hvS
    have hv9 : deg2 L v = 9 := (𝒜.mp                 (𝒢.mp                hv).1).2
    obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L v)
    exact hc ((hq c hvS).trans (hq cb (hD_cb v hv)).symm)
  have hA_not_c : ∀ c : Fin 4, c ≠ cstar → ∀ a ∈ A, a ∉ supp L c3 c := by
    intro c hc a ha haS
    have ha9 : deg2 L a = 9 := (𝒜.mp                 (𝒬.mp                ha).2).2
    obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L a)
    have h1 := hq cstar ((mem_supp_iff L c3 cstar a).mpr ⟨Bv, hBvL3, (𝒬.mp                ha).1, rfl⟩)
    exact hc ((hq c haS).trans h1.symm)
  -- Maximal matching Ncstar on D (disjoint from S cstar!)
  have h2L2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (𝒜.mp                 he).2
  obtain ⟨Ncs, hNcs_L2, hNcs_D, hNcs_disj, hNcs_max⟩ :=
    E19H3R1Analytic.exists_maximal_matching (L2 L) h2L2 D.card D rfl
  set RD : Finset (Fin 12) := D \ Ncs.biUnion id
  have hRD_V9 : RD ⊆ V9 L := fun z hz => (𝒢.mp                (𝒢.mp                hz).1).1
  have hRD_notBv : ∀ r ∈ RD, r ∉ Bv := fun r hr => (𝒢.mp                (𝒢.mp                hr).1).2
  -- Free vertices wx ∈ freeSet cx \ Bv and wy ∈ freeSet cy \ Bv
  have hwx_ex : ∃ wx : Fin 12, wx ∈ freeSet L c3 cx \ Bv := by
    by_contra hno; push Not at hno
    apply hnot_r1 cx hcx_s hcx_b; intro z hz
    by_contra hznot
    exact hno z (𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hznot⟩, (𝒢.mp                hz).2⟩)
  have hwy_ex : ∃ wy : Fin 12, wy ∈ freeSet L c3 cy \ Bv := by
    by_contra hno; push Not at hno
    apply hnot_r1 cy hcy_s hcy_b; intro z hz
    by_contra hznot
    exact hno z (𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hznot⟩, (𝒢.mp                hz).2⟩)
  obtain ⟨wx, hwx⟩ := hwx_ex
  obtain ⟨wy, hwy⟩ := hwy_ex
  -- Helper to pack (Nx, Ny) with Ncs into N : Fin 4 → _
  have hpack : ∀ (Nx Ny : Finset (Finset (Fin 12))),
      Nx ⊆ L2 L → (∀ e ∈ Nx, Disjoint e (supp L c3 cx)) →
      (∀ e₁ ∈ Nx, ∀ e₂ ∈ Nx, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      Ny ⊆ L2 L → (∀ e ∈ Ny, Disjoint e (supp L c3 cy)) →
      (∀ e₁ ∈ Ny, ∀ e₂ ∈ Ny, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      (∀ a ∈ A, a ∈ Nx.biUnion id ∨ a ∈ Ny.biUnion id) →
      (∀ r ∈ RD, r ∈ Nx.biUnion id ∨ r ∈ Ny.biUnion id) →
      ∃ N : Fin 4 → Finset (Finset (Fin 12)),
        (∀ c, N c ⊆ L2 L) ∧ (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N c).biUnion id) := by
    intro Nx Ny hNxL hNxS hNxM hNyL hNyS hNyM hAcov hRDcov
    let N : Fin 4 → Finset (Finset (Fin 12)) := fun c =>
      if c = cstar then Ncs else if c = cx then Nx else if c = cy then Ny else ∅
    refine ⟨N, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp [N]; split_ifs
      · exact hNcs_L2
      · exact hNxL
      · exact hNyL
      · exact 𝓇                   _
    · intro c e he; dsimp [N] at he; split_ifs at he with h1 h2 h3
      · subst h1; rw [𝒦                   ]; intro z hze hzS
        exact hD_not_c cstar hcb.symm z (hNcs_D e he hze) hzS
      · subst h2; exact hNxS e he
      · subst h3; exact hNyS e he
      · exact (𝒳                   _ he).elim
    · intro c; dsimp [N]; split_ifs
      · exact hNcs_disj
      · exact hNxM
      · exact hNyM
      · intro _ h; exact (𝒳                   _ h).elim
    · intro v hv9
      by_cases hvBv : v ∈ Bv
      · rcases hAcov v (𝒬.mpr                ⟨hvBv, hv9⟩) with hx | hy
        · exact ⟨cx, by dsimp [N]; rw [if_neg hcx_s, if_pos rfl]; exact hx⟩
        · exact ⟨cy, by dsimp [N]; rw [if_neg hcy_s, if_neg hcx_y.symm, if_pos rfl]; exact hy⟩
      · have hvD : v ∈ D := 𝒢.mpr                ⟨hv9, hvBv⟩
        by_cases hvN : v ∈ Ncs.biUnion id
        · exact ⟨cstar, by dsimp [N]; rw [if_pos rfl]; exact hvN⟩
        · rcases hRDcov v (𝒢.mpr                ⟨hvD, hvN⟩) with hx | hy
          · exact ⟨cx, by dsimp [N]; rw [if_neg hcx_s, if_pos rfl]; exact hx⟩
          · exact ⟨cy, by dsimp [N]; rw [if_neg hcy_s, if_neg hcx_y.symm, if_pos rfl]; exact hy⟩
  -- Helper: singleton edge {a, w} is a valid matching in color c ∈ {cx, cy}
  have hsing_ok : ∀ (c : Fin 4), c ≠ cstar → ∀ a ∈ A, ∀ w ∈ freeSet L c3 c \ Bv,
      ({({a, w} : Finset (Fin 12))} : Finset (Finset (Fin 12))) ⊆ L2 L ∧
      (∀ e ∈ ({({a, w} : Finset (Fin 12))} : Finset (Finset (Fin 12))), Disjoint e (supp L c3 c)) ∧
      (∀ e₁ ∈ ({({a, w} : Finset (Fin 12))} : Finset (Finset (Fin 12))),
        ∀ e₂ ∈ ({({a, w} : Finset (Fin 12))} : Finset (Finset (Fin 12))), e₁ ≠ e₂ → Disjoint e₁ e₂) := by
    intro c hc a ha w hw
    refine ⟨𝒾.mpr                           (pair_mem_L2_of_v9_not_mem L hsize hlin hcov hw12
      (𝒬.mp                ha).2 hBvL3 (𝒬.mp                ha).1 (𝒢.mp                hw).2),
      fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => by
        rw [𝒥                   ] at he₁ he₂; exact (hne (he₁.trans he₂.symm)).elim⟩
    rw [𝒥                   ] at he; subst he
    rw [𝒦                   ]; intro z hze hzS
    simp only [𝒩                , 𝒥                   ] at hze
    rcases hze with rfl | rfl
    · exact hA_not_c c hc z ha hzS
    · exact (𝒢.mp                (𝒢.mp                hw).1).2 hzS
  -- Helper: every r ∈ RD is in freeSet cx \ Bv and freeSet cy \ Bv
  have hRD_fx : ∀ r ∈ RD, r ∈ freeSet L c3 cx \ Bv := fun r hr =>
    𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hD_not_c cx hcx_b r (𝒢.mp                hr).1⟩, hRD_notBv r hr⟩
  have hRD_fy : ∀ r ∈ RD, r ∈ freeSet L c3 cy \ Bv := fun r hr =>
    𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hD_not_c cy hcy_b r (𝒢.mp                hr).1⟩, hRD_notBv r hr⟩
  -- Pick a1 ∈ A (and optional a2 if A.card = 2)
  obtain ⟨a1, ha1A⟩ := 𝒶.mp               (by omega : 0 < A.card)
  by_cases hRD0 : RD = ∅
  · by_cases hA1 : A.card = 1
    · have hAeq : A = {a1} := by
        obtain ⟨x, hx⟩ := 𝓂.mp                  hA1
        have : a1 ∈ ({x} : Finset (Fin 12)) := hx ▸ ha1A; rw [hx, 𝒥.mp                    this]
      obtain ⟨h1, h2, h3⟩ := hsing_ok cx hcx_s a1 ha1A wx hwx
      exact hpack {{a1, wx}} ∅ h1 h2 h3 (𝓇                   _) (fun _ h => (𝒳                   _ h).elim)
        (fun _ h => (𝒳                   _ h).elim)
        (fun a ha => Or.inl (by rw [hAeq, 𝒥                   ] at ha; subst ha; exact 𝒞.mpr                  ⟨{a, wx}, by simp, by simp⟩))
        (fun r hr => by rw [hRD0] at hr; exact (𝒳                   _ hr).elim)
    · have hA2 : A.card = 2 := by omega
      obtain ⟨a2, ha2'⟩ := 𝒶.mp               (by have := 𝒲                         ha1A; omega : 0 < (A.erase a1).card)
      have ha2A : a2 ∈ A := 𝒰                       ha2'
      have ha12 : a1 ≠ a2 := (𝒷                      ha2').symm
      have hAeq : A = {a1, a2} := 𝒵                             
        (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [𝓀                ha12]; omega) |>.symm
      obtain ⟨h1, h2, h3⟩ := hsing_ok cx hcx_s a1 ha1A wx hwx
      obtain ⟨k1, k2, k3⟩ := hsing_ok cy hcy_s a2 ha2A wy hwy
      exact hpack {{a1, wx}} {{a2, wy}} h1 h2 h3 k1 k2 k3
        (fun a ha => by
          rw [hAeq] at ha; simp at ha; rcases ha with rfl | rfl
          · exact Or.inl (𝒞.mpr                  ⟨{a, wx}, by simp, by simp⟩)
          · exact Or.inr (𝒞.mpr                  ⟨{a, wy}, by simp, by simp⟩))
        (fun r hr => by rw [hRD0] at hr; exact (𝒳                   _ hr).elim)
  · -- RD is nonempty: lies in a single 3-block BD ∈ L3, so RD.card ∈ {1, 2, 3}
    have hRDne : RD.Nonempty := 𝓜.mpr                            hRD0
    obtain ⟨BD, hBDL3, hBD3, hRD_BD⟩ := indep_v9_in_single_block L hsize hlin hcov hw12 hRD_V9 hNcs_max hRDne
    have hRD_le3 : RD.card ≤ 3 := (𝒱                   hRD_BD).trans (by omega)
    obtain ⟨r1, hr1⟩ := hRDne
    by_cases hRD1 : RD.card = 1
    · have hRDeq : RD = {r1} := by
        obtain ⟨x, hx⟩ := 𝓂.mp                  hRD1
        have : r1 ∈ ({x} : Finset (Fin 12)) := hx ▸ hr1; rw [hx, 𝒥.mp                    this]
      obtain ⟨h1, h2, h3⟩ := hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)
      by_cases hA1 : A.card = 1
      · have hAeq : A = {a1} := by
          obtain ⟨x, hx⟩ := 𝓂.mp                  hA1
          have : a1 ∈ ({x} : Finset (Fin 12)) := hx ▸ ha1A; rw [hx, 𝒥.mp                    this]
        exact hpack {{a1, r1}} ∅ h1 h2 h3 (𝓇                   _) (fun _ h => (𝒳                   _ h).elim)
          (fun _ h => (𝒳                   _ h).elim)
          (fun a ha => Or.inl (by rw [hAeq, 𝒥                   ] at ha; subst ha; exact 𝒞.mpr                  ⟨{a, r1}, by simp, by simp⟩))
          (fun r hr => Or.inl (by rw [hRDeq, 𝒥                   ] at hr; subst hr; exact 𝒞.mpr                  ⟨{a1, r}, by simp, by simp⟩))
      · have hA2 : A.card = 2 := by omega
        obtain ⟨a2, ha2'⟩ := 𝒶.mp               (by have := 𝒲                         ha1A; omega : 0 < (A.erase a1).card)
        have ha2A : a2 ∈ A := 𝒰                       ha2'
        have ha12 : a1 ≠ a2 := (𝒷                      ha2').symm
        have hAeq : A = {a1, a2} := 𝒵                             
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [𝓀                ha12]; omega) |>.symm
        obtain ⟨k1, k2, k3⟩ := hsing_ok cy hcy_s a2 ha2A wy hwy
        exact hpack {{a1, r1}} {{a2, wy}} h1 h2 h3 k1 k2 k3
          (fun a ha => by
            rw [hAeq] at ha; simp at ha; rcases ha with rfl | rfl
            · exact Or.inl (𝒞.mpr                  ⟨{a, r1}, by simp, by simp⟩)
            · exact Or.inr (𝒞.mpr                  ⟨{a, wy}, by simp, by simp⟩))
          (fun r hr => Or.inl (by rw [hRDeq, 𝒥                   ] at hr; subst hr; exact 𝒞.mpr                  ⟨{a1, r}, by simp, by simp⟩))
    · obtain ⟨r2, hr2'⟩ := 𝒶.mp               (by have := 𝒲                         hr1; omega : 0 < (RD.erase r1).card)
      have hr2 : r2 ∈ RD := 𝒰                       hr2'
      have hr12 : r1 ≠ r2 := (𝒷                      hr2').symm
      by_cases hRD2 : RD.card = 2
      · have hRDeq : RD = {r1, r2} := 𝒵                             
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [𝓀                hr12]; omega) |>.symm
        by_cases hA1 : A.card = 1
        · have hAeq : A = {a1} := by
            obtain ⟨x, hx⟩ := 𝓂.mp                  hA1
            have : a1 ∈ ({x} : Finset (Fin 12)) := hx ▸ ha1A; rw [hx, 𝒥.mp                    this]
          obtain ⟨h1, h2, h3⟩ := hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)
          obtain ⟨k1, k2, k3⟩ := hsing_ok cy hcy_s a1 ha1A r2 (hRD_fy r2 hr2)
          exact hpack {{a1, r1}} {{a1, r2}} h1 h2 h3 k1 k2 k3
            (fun a ha => Or.inl (by rw [hAeq, 𝒥                   ] at ha; subst ha; exact 𝒞.mpr                  ⟨{a, r1}, by simp, by simp⟩))
            (fun r hr => by
              rw [hRDeq] at hr; simp at hr; rcases hr with rfl | rfl
              · exact Or.inl (𝒞.mpr                  ⟨{a1, r}, by simp, by simp⟩)
              · exact Or.inr (𝒞.mpr                  ⟨{a1, r}, by simp, by simp⟩))
        · have hA2 : A.card = 2 := by omega
          obtain ⟨a2, ha2'⟩ := 𝒶.mp               (by have := 𝒲                         ha1A; omega : 0 < (A.erase a1).card)
          have ha2A : a2 ∈ A := 𝒰                       ha2'
          have ha12 : a1 ≠ a2 := (𝒷                      ha2').symm
          have hAeq : A = {a1, a2} := 𝒵                             
            (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [𝓀                ha12]; omega) |>.symm
          have ha1r1 : a1 ≠ r1 := fun h => hRD_notBv r1 hr1 (h ▸ (𝒬.mp                ha1A).1)
          have ha1r2 : a1 ≠ r2 := fun h => hRD_notBv r2 hr2 (h ▸ (𝒬.mp                ha1A).1)
          have ha2r1 : a2 ≠ r1 := fun h => hRD_notBv r1 hr1 (h ▸ (𝒬.mp                ha2A).1)
          have ha2r2 : a2 ≠ r2 := fun h => hRD_notBv r2 hr2 (h ▸ (𝒬.mp                ha2A).1)
          have hdisj_e : Disjoint ({a1, r1} : Finset (Fin 12)) {a2, r2} := by
            rw [𝒦                   ]; intro z hz1 hz2; simp at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact ha12 rfl
            · exact ha1r2 rfl
            · exact ha2r1 rfl
            · exact hr12 rfl
          let Nx : Finset (Finset (Fin 12)) := {{a1, r1}, {a2, r2}}
          refine hpack Nx ∅ ?_ ?_ ?_ (𝓇                   _) (fun _ h => (𝒳                   _ h).elim)
            (fun _ h => (𝒳                   _ h).elim) ?_ ?_
          · intro e he; simp only [Nx, 𝒩                , 𝒥                   ] at he
            rcases he with rfl | rfl
            · exact (hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)).1 (𝒸                         _)
            · exact (hsing_ok cx hcx_s a2 ha2A r2 (hRD_fx r2 hr2)).1 (𝒸                         _)
          · intro e he; simp only [Nx, 𝒩                , 𝒥                   ] at he
            rcases he with rfl | rfl
            · exact (hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)).2.1 _ (𝒸                         _)
            · exact (hsing_ok cx hcx_s a2 ha2A r2 (hRD_fx r2 hr2)).2.1 _ (𝒸                         _)
          · intro e₁ he₁ e₂ he₂ hne; simp only [Nx, 𝒩                , 𝒥                   ] at he₁ he₂
            rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
            · exact (hne rfl).elim
            · exact hdisj_e
            · exact hdisj_e.symm
            · exact (hne rfl).elim
          · intro a ha; rw [hAeq] at ha; simp at ha; rcases ha with rfl | rfl
            · exact Or.inl (𝒞.mpr                  ⟨{a, r1}, by simp [Nx], by simp⟩)
            · exact Or.inl (𝒞.mpr                  ⟨{a, r2}, by simp [Nx], by simp⟩)
          · intro r hr; rw [hRDeq] at hr; simp at hr; rcases hr with rfl | rfl
            · exact Or.inl (𝒞.mpr                  ⟨{a1, r}, by simp [Nx], by simp⟩)
            · exact Or.inl (𝒞.mpr                  ⟨{a2, r}, by simp [Nx], by simp⟩)
      · -- RD.card = 3, so RD = BD = {r1, r2, r3} ⊆ V9!
        have hRD3 : RD.card = 3 := by have := 𝒶.mpr               ⟨r1, hr1⟩; omega
        obtain ⟨r3, hr3''⟩ := 𝒶.mp               (by
          have := 𝒲                         hr1; have := 𝒲                         hr2'; omega : 0 < ((RD.erase r1).erase r2).card)
        have hr3' : r3 ∈ RD.erase r1 := 𝒰                       hr3''
        have hr3 : r3 ∈ RD := 𝒰                       hr3'
        have hr13 : r1 ≠ r3 := (𝒷                      hr3').symm
        have hr23 : r2 ≠ r3 := (𝒷                      hr3'').symm
        have hRDeq : RD = {r1, r2, r3} := 𝒵                             
          (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
          (by rw [𝒽                            (by simp [hr12, hr13]), 𝓀                hr23]; omega) |>.symm
        have hBD_eq : RD = BD := 𝒵                              hRD_BD (by omega)
        have hBD9 : BD ⊆ V9 L := hBD_eq ▸ hRD_V9
        have hBD_cb : c3 ⟨BD, hBDL3⟩ = cb := by
          have hr19 : deg2 L r1 = 9 := (𝒜.mp                 (hRD_V9 hr1)).2
          obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L r1)
          exact (hq _ ((mem_supp_iff L c3 _ r1).mpr ⟨BD, hBDL3, hRD_BD hr1, rfl⟩)).trans (hq cb (hD_cb r1 (𝒢.mp                hr1).1)).symm
        by_cases hA1 : A.card = 1
        · have hAeq : A = {a1} := by
            obtain ⟨x, hx⟩ := 𝓂.mp                  hA1
            have : a1 ∈ ({x} : Finset (Fin 12)) := hx ▸ ha1A; rw [hx, 𝒥.mp                    this]
          -- Prove 2 ≤ (freeSet cx \ BD).card so ∃ z ∈ (freeSet cx \ BD) \ {a1}!
          have hfx_ge2 : 2 ≤ (freeSet L c3 cx \ BD).card := by
            have hne0 : 1 ≤ (freeSet L c3 cx \ BD).card := by
              by_contra h0
              have hemp : freeSet L c3 cx \ BD = ∅ := 𝓠.mp                   (by omega)
              apply no_blocked_of_full_v9_triple L hsize hlin hcov hex4 hw12 hno3 c3 hc3 hBDL3 hBD3 hBD9 cx (hBD_cb ▸ hcx_b)
              intro z hz; by_contra hznot
              have hm : z ∈ freeSet L c3 cx \ BD :=
                𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hznot⟩, (𝒢.mp                hz).2⟩
              rw [hemp] at hm; exact 𝒳                   _ hm
            by_contra hlt
            have h1 : (freeSet L c3 cx \ BD).card = 1 := by omega
            obtain ⟨w0, hw0_eq, hother, _, _⟩ :=
              sparse_of_full_v9_triple_one_free L hsize hlin hcov hle5 hw12 hno3 c3 hc3 hBDL3 hBD3 hBD9
                (hBD_cb ▸ hcx_b) h1
            have ha1_in : a1 ∈ freeSet L c3 cx \ BD :=
              𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hA_not_c cx hcx_s a1 ha1A⟩,
                fun h => hRD_notBv a1 (hBD_eq.symm ▸ h) (𝒬.mp                ha1A).1⟩
            rw [hw0_eq, 𝒥                   ] at ha1_in
            rw [← ha1_in] at hother
            -- Find another block B' ∈ C_{cb} \ {BD} covering (univ \ Bv) \ BD (size 6 > 0)!
            have hex_w : ((𝒯           \ Bv) \ BD).Nonempty := by
              have hWcard : (𝒯           \ Bv).card = 9 := by
                rw [𝒻                           (𝓐                  _), 𝓏               , 𝓎               , hBv3]
              have hBD_subW : BD ⊆ 𝒯           \ Bv := fun z hz =>
                𝒢.mpr                ⟨𝒪               _, hRD_notBv z (hBD_eq.symm ▸ hz)⟩
              have := 𝒻                           hBD_subW
              exact 𝒶.mp               (by omega)
            obtain ⟨w, hw⟩ := hex_w
            obtain ⟨hwW, hwNotBD⟩ := 𝒢.mp                hw
            obtain ⟨B', hB'L3, hwB', hB'cb⟩ := (mem_supp_iff L c3 cb w).mp (hblk hwW)
            have hB'ne : B' ≠ BD := fun h => hwNotBD (h ▸ hwB')
            have ha1_B' : a1 ∈ B' := (hother B' hB'L3 hB'ne (fun _ h => hcx_b (h.symm.trans hB'cb))).2
            have ha19 : deg2 L a1 = 9 := (𝒜.mp                 (𝒬.mp                ha1A).2).2
            obtain ⟨_, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L a1)
            have hB'eq : B' = Bv := (huniq B' hB'L3 ha1_B').trans (huniq Bv hBvL3 (𝒬.mp                ha1A).1).symm
            exact hcb (hB'cb.symm.trans (by subst hB'eq; rfl))
          have ha1_in : a1 ∈ freeSet L c3 cx \ BD :=
            𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hA_not_c cx hcx_s a1 ha1A⟩,
              fun h => hRD_notBv a1 (hBD_eq.symm ▸ h) (𝒬.mp                ha1A).1⟩
          obtain ⟨z, hz'⟩ := 𝒶.mp               (by have := 𝒲                         ha1_in; omega : 0 < ((freeSet L c3 cx \ BD).erase a1).card)
          have hza1 : z ≠ a1 := 𝒷                      hz'
          have hz_fx : z ∈ freeSet L c3 cx \ BD := 𝒰                       hz'
          have hzNotBD : z ∉ BD := (𝒢.mp                hz_fx).2
          have hzNotSx : z ∉ supp L c3 cx := (𝒢.mp                (𝒢.mp                hz_fx).1).2
          have ha1r1 : a1 ≠ r1 := fun h => hRD_notBv r1 hr1 (h ▸ (𝒬.mp                ha1A).1)
          have ha1r3 : a1 ≠ r3 := fun h => hRD_notBv r3 hr3 (h ▸ (𝒬.mp                ha1A).1)
          have hr1z : r1 ≠ z := fun h => hzNotBD (h ▸ hRD_BD hr1)
          have hdisj_e : Disjoint ({a1, r1} : Finset (Fin 12)) {r3, z} := by
            rw [𝒦                   ]; intro u hu1 hu2; simp at hu1 hu2
            rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact ha1r3 rfl
            · exact hza1 rfl
            · exact hr13 rfl
            · exact hr1z rfl
          let Nx : Finset (Finset (Fin 12)) := {{a1, r1}, {r3, z}}
          obtain ⟨k1, k2, k3⟩ := hsing_ok cy hcy_s a1 ha1A r2 (hRD_fy r2 hr2)
          refine hpack Nx {{a1, r2}} ?_ ?_ ?_ k1 k2 k3 ?_ ?_
          · intro e he; simp only [Nx, 𝒩                , 𝒥                   ] at he
            rcases he with rfl | rfl
            · exact (hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)).1 (𝒸                         _)
            · exact pair_mem_L2_of_v9_not_mem L hsize hlin hcov hw12 (hRD_V9 hr3) hBDL3 (hRD_BD hr3) hzNotBD
          · intro e he; simp only [Nx, 𝒩                , 𝒥                   ] at he
            rcases he with rfl | rfl
            · exact (hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)).2.1 _ (𝒸                         _)
            · rw [𝒦                   ]; intro u hue huS; simp at hue
              rcases hue with rfl | rfl
              · exact hD_not_c cx hcx_b u (𝒢.mp                hr3).1 huS
              · exact hzNotSx huS
          · intro e₁ he₁ e₂ he₂ hne; simp only [Nx, 𝒩                , 𝒥                   ] at he₁ he₂
            rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
            · exact (hne rfl).elim
            · exact hdisj_e
            · exact hdisj_e.symm
            · exact (hne rfl).elim
          · intro a ha; rw [hAeq, 𝒥                   ] at ha; subst ha
            exact Or.inl (𝒞.mpr                  ⟨{a, r1}, by simp [Nx], by simp⟩)
          · intro r hr; rw [hRDeq] at hr; simp at hr; rcases hr with rfl | rfl | rfl
            · exact Or.inl (𝒞.mpr                  ⟨{a1, r}, by simp [Nx], by simp⟩)
            · exact Or.inr (𝒞.mpr                  ⟨{a1, r}, by simp, by simp⟩)
            · exact Or.inl (𝒞.mpr                  ⟨{r, z}, by simp [Nx], by simp⟩)
        · -- A.card = 2, RD.card = 3: Nx = {{a1, r1}, {a2, r2}}, Ny = {{a1, r3}}
          have hA2 : A.card = 2 := by omega
          obtain ⟨a2, ha2'⟩ := 𝒶.mp               (by have := 𝒲                         ha1A; omega : 0 < (A.erase a1).card)
          have ha2A : a2 ∈ A := 𝒰                       ha2'
          have ha12 : a1 ≠ a2 := (𝒷                      ha2').symm
          have hAeq : A = {a1, a2} := 𝒵                             
            (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [𝓀                ha12]; omega) |>.symm
          have ha1r2 : a1 ≠ r2 := fun h => hRD_notBv r2 hr2 (h ▸ (𝒬.mp                ha1A).1)
          have ha2r1 : a2 ≠ r1 := fun h => hRD_notBv r1 hr1 (h ▸ (𝒬.mp                ha2A).1)
          have hdisj_e : Disjoint ({a1, r1} : Finset (Fin 12)) {a2, r2} := by
            rw [𝒦                   ]; intro z hz1 hz2; simp at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact ha12 rfl
            · exact ha1r2 rfl
            · exact ha2r1 rfl
            · exact hr12 rfl
          let Nx : Finset (Finset (Fin 12)) := {{a1, r1}, {a2, r2}}
          obtain ⟨k1, k2, k3⟩ := hsing_ok cy hcy_s a1 ha1A r3 (hRD_fy r3 hr3)
          refine hpack Nx {{a1, r3}} ?_ ?_ ?_ k1 k2 k3 ?_ ?_
          · intro e he; simp only [Nx, 𝒩                , 𝒥                   ] at he
            rcases he with rfl | rfl
            · exact (hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)).1 (𝒸                         _)
            · exact (hsing_ok cx hcx_s a2 ha2A r2 (hRD_fx r2 hr2)).1 (𝒸                         _)
          · intro e he; simp only [Nx, 𝒩                , 𝒥                   ] at he
            rcases he with rfl | rfl
            · exact (hsing_ok cx hcx_s a1 ha1A r1 (hRD_fx r1 hr1)).2.1 _ (𝒸                         _)
            · exact (hsing_ok cx hcx_s a2 ha2A r2 (hRD_fx r2 hr2)).2.1 _ (𝒸                         _)
          · intro e₁ he₁ e₂ he₂ hne; simp only [Nx, 𝒩                , 𝒥                   ] at he₁ he₂
            rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
            · exact (hne rfl).elim
            · exact hdisj_e
            · exact hdisj_e.symm
            · exact (hne rfl).elim
          · intro a ha; rw [hAeq] at ha; simp at ha; rcases ha with rfl | rfl
            · exact Or.inl (𝒞.mpr                  ⟨{a, r1}, by simp [Nx], by simp⟩)
            · exact Or.inl (𝒞.mpr                  ⟨{a, r2}, by simp [Nx], by simp⟩)
          · intro r hr; rw [hRDeq] at hr; simp at hr; rcases hr with rfl | rfl | rfl
            · exact Or.inl (𝒞.mpr                  ⟨{a1, r}, by simp [Nx], by simp⟩)
            · exact Or.inl (𝒞.mpr                  ⟨{a2, r}, by simp [Nx], by simp⟩)
            · exact Or.inr (𝒞.mpr                  ⟨{a1, r}, by simp, by simp⟩)

/-- **Regime 2b (`V_9`-covering when EVERY `v ∈ V_9` has `0` blocked colors)**:
Two maximal matchings on `V_9` leave at most `3` vertices in a single `3`-block `Bv`, closed by
unblocked colors and `sparse_of_full_v9_triple_one_free`. -/
private theorem exists_v9_cover_regime2b (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno_blk : ∀ v ∈ V9 L, ∀ (B : Finset (Fin 12)) (hBL3 : B ∈ L3 L), v ∈ B → ∀ c : Fin 4, c ≠ c3 ⟨B, hBL3⟩ →
      ¬ (𝒯           \ B ⊆ supp L c3 c)) :
    ∃ N : Fin 4 → Finset (Finset (Fin 12)),
      (∀ c, N c ⊆ L2 L) ∧
      (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N c).biUnion id) := by
  have h2L2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (𝒜.mp                 he).2
  let c0 : Fin 4 := 0
  set U0 := V9 L \ supp L c3 c0
  obtain ⟨M0, hM0_L2, hM0_U0, hM0_disj, hM0_max⟩ :=
    E19H3R1Analytic.exists_maximal_matching (L2 L) h2L2 U0.card U0 rfl
  set R0 := U0 \ M0.biUnion id
  have hR0_V9 : R0 ⊆ V9 L := fun z hz => (𝒢.mp                (𝒢.mp                hz).1).1
  have hR0_not0 : ∀ z ∈ R0, z ∉ supp L c3 c0 := fun z hz => (𝒢.mp                (𝒢.mp                hz).1).2
  -- Choose c1 ≠ c0 such that R0 is disjoint from supp L c3 c1
  have hc1_ex : ∃ c1 : Fin 4, c1 ≠ c0 ∧ ∀ z ∈ R0, z ∉ supp L c3 c1 := by
    by_cases hne : R0.Nonempty
    · obtain ⟨Br, hBrL3, _, hR0_Br⟩ := indep_v9_in_single_block L hsize hlin hcov hw12 hR0_V9 hM0_max hne
      set cr := c3 ⟨Br, hBrL3⟩
      have hcr0 : cr ≠ c0 := by
        obtain ⟨r, hr⟩ := hne
        exact fun h => hR0_not0 r hr (h ▸ (mem_supp_iff L c3 cr r).mpr ⟨Br, hBrL3, hR0_Br hr, rfl⟩)
      let c1 : Fin 4 := if cr.1 = 1 then 2 else 1
      have hc1_0 : c1 ≠ c0 := by dsimp [c1, c0]; split_ifs <;> decide
      have hc1_r : c1 ≠ cr := by
        intro h; dsimp [c1] at h; split_ifs at h with h1
        · have : cr.1 = 2 := congrArg Fin.val h.symm; omega
        · exact h1 (congrArg Fin.val h.symm)
      refine ⟨c1, hc1_0, fun z hz hzS => ?_⟩
      have hz9 : deg2 L z = 9 := (𝒜.mp                 (hR0_V9 hz)).2
      obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L z)
      exact hc1_r ((hq c1 hzS).trans (hq cr ((mem_supp_iff L c3 cr z).mpr ⟨Br, hBrL3, hR0_Br hz, rfl⟩)).symm)
    · rw [𝓛                               ] at hne
      exact ⟨1, by decide, fun z hz => by rw [hne] at hz; exact (𝒳                   _ hz).elim⟩
  obtain ⟨c1, hc1_0, hR0_not1⟩ := hc1_ex
  set U1 := (V9 L ∩ supp L c3 c0) ∪ R0
  have hU1_not1 : ∀ z ∈ U1, z ∉ supp L c3 c1 := by
    intro z hz hzS
    rcases 𝓃.mp                hz with h0 | hR
    · have hz9 : deg2 L z = 9 := (𝒜.mp                 (𝒬.mp                h0).1).2
      obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L z)
      exact hc1_0 ((hq c1 hzS).trans (hq c0 (𝒬.mp                h0).2).symm)
    · exact hR0_not1 z hR hzS
  have hU1_disj_M0 : Disjoint U1 (M0.biUnion id) := by
    rw [𝒦                   ]; intro z hzU1 hzM0
    obtain ⟨e, heM0, hze⟩ := 𝒞.mp                  hzM0
    have hzU0 := hM0_U0 e heM0 hze
    rcases 𝓃.mp                hzU1 with h0 | hR
    · exact (𝒢.mp                hzU0).2 (𝒬.mp                h0).2
    · exact (𝒢.mp                hR).2 (𝒞.mpr                  ⟨e, heM0, hze⟩)
  obtain ⟨M1, hM1_L2, hM1_U1, hM1_disj, hM1_max⟩ :=
    E19H3R1Analytic.exists_maximal_matching (L2 L) h2L2 U1.card U1 rfl
  set R1 := U1 \ M1.biUnion id
  have hR1_V9 : R1 ⊆ V9 L := fun z hz => by
    rcases 𝓃.mp                (𝒢.mp                hz).1 with h0 | hR
    · exact (𝒬.mp                h0).1
    · exact hR0_V9 hR
  -- Every v ∈ V9 \ R1 is already covered by M0 ∪ M1!
  have hcov_rest : ∀ v ∈ V9 L, v ∉ R1 → v ∈ M0.biUnion id ∨ v ∈ M1.biUnion id := by
    intro v hv9 hvNotR1
    by_cases hv0 : v ∈ supp L c3 c0
    · refine Or.inr ?_
      by_contra hnotM1
      exact hvNotR1 (𝒢.mpr                ⟨𝓑                     _ (𝒬.mpr                ⟨hv9, hv0⟩), hnotM1⟩)
    · by_cases hvM0 : v ∈ M0.biUnion id
      · exact Or.inl hvM0
      · refine Or.inr ?_
        by_contra hnotM1
        exact hvNotR1 (𝒢.mpr                ⟨𝓉                      _
          (𝒢.mpr                ⟨𝒢.mpr                ⟨hv9, hv0⟩, hvM0⟩), hnotM1⟩)
  -- Check R1 = ∅
  by_cases hR1_emp : R1 = ∅
  · let N : Fin 4 → Finset (Finset (Fin 12)) := fun c => if c = c0 then M0 else if c = c1 then M1 else ∅
    refine ⟨N, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp [N]; split_ifs
      · exact hM0_L2
      · exact hM1_L2
      · exact 𝓇                   _
    · intro c e he; dsimp [N] at he; split_ifs at he with h0 h1
      · subst h0; rw [𝒦                   ]; intro z hze hzS; exact (𝒢.mp                (hM0_U0 e he hze)).2 hzS
      · subst h1; rw [𝒦                   ]; intro z hze hzS; exact hU1_not1 z (hM1_U1 e he hze) hzS
      · exact (𝒳                   _ he).elim
    · intro c; dsimp [N]; split_ifs
      · exact hM0_disj
      · exact hM1_disj
      · intro _ h; exact (𝒳                   _ h).elim
    · intro v hv9
      have hvNot : v ∉ R1 := by rw [hR1_emp]; exact 𝒳                   _
      rcases hcov_rest v hv9 hvNot with h0 | h1
      · exact ⟨c0, by dsimp [N]; exact h0⟩
      · exact ⟨c1, by dsimp [N]; rw [if_neg hc1_0, if_pos rfl]; exact h1⟩
  -- R1 is nonempty: lies in a single 3-block Bv (color cstar ≠ c1)
  have hR1_ne : R1.Nonempty := 𝓜.mpr                            hR1_emp
  obtain ⟨Bv, hBvL3, hBv3, hR1_Bv⟩ := indep_v9_in_single_block L hsize hlin hcov hw12 hR1_V9 hM1_max hR1_ne
  set cstar := c3 ⟨Bv, hBvL3⟩
  have hR1_le3 : R1.card ≤ 3 := (𝒱                   hR1_Bv).trans (by omega)
  have hcstar_ne1 : cstar ≠ c1 := by
    obtain ⟨r, hr⟩ := hR1_ne
    exact fun h => hU1_not1 r (𝒢.mp                hr).1 (h ▸ (mem_supp_iff L c3 cstar r).mpr ⟨Bv, hBvL3, hR1_Bv hr, rfl⟩)
  -- Every c ≠ cstar has nonempty freeSet c \ Bv (by hno_blk!)
  have hfree_pos : ∀ c : Fin 4, c ≠ cstar → 1 ≤ (freeSet L c3 c \ Bv).card := by
    intro c hc
    obtain ⟨r, hr⟩ := hR1_ne
    by_contra h0
    have hemp : freeSet L c3 c \ Bv = ∅ := 𝓠.mp                   (by omega)
    apply hno_blk r (hR1_V9 hr) Bv hBvL3 (hR1_Bv hr) c hc
    intro z hz; by_contra hznot
    have hm : z ∈ freeSet L c3 c \ Bv :=
      𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hznot⟩, (𝒢.mp                hz).2⟩
    rw [hemp] at hm; exact 𝒳                   _ hm
  -- Pick the two other colors c2 ≠ c3' in Fin 4 \ {c0, c1}
  have hc23_ex : ∃ c2 c3' : Fin 4, c2 ≠ c0 ∧ c2 ≠ c1 ∧ c3' ≠ c0 ∧ c3' ≠ c1 ∧ c2 ≠ c3' := by
    set R := (𝒯           : Finset (Fin 4)) \ {c0, c1}
    have hRcard : R.card = 2 := by
      rw [𝒻                           (𝓐                  _), 𝓏               , 𝓎               ,
        𝓀                hc1_0.symm]
    obtain ⟨c2, c3', h23, hReq⟩ := 𝓌.mp                  hRcard
    have hc2 : c2 ∈ R := by rw [hReq]; simp
    have hc3' : c3' ∈ R := by rw [hReq]; simp
    simp only [R, 𝒢               , 𝒪              , true_and, 𝒩                ,
      𝒥                   , not_or] at hc2 hc3'
    exact ⟨c2, c3', hc2.1, hc2.2, hc3'.1, hc3'.2, h23⟩
  obtain ⟨c2, c3', hc20, hc21, hc30, hc31, hc23⟩ := hc23_ex
  -- Helper to pack (M0', M1', M2', M3') for colors (c0, c1, c2, c3')
  have hpack4 : ∀ (M0' M1' M2' M3' : Finset (Finset (Fin 12))),
      M0' ⊆ L2 L → (∀ e ∈ M0', Disjoint e (supp L c3 c0)) → (∀ e₁ ∈ M0', ∀ e₂ ∈ M0', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      M1' ⊆ L2 L → (∀ e ∈ M1', Disjoint e (supp L c3 c1)) → (∀ e₁ ∈ M1', ∀ e₂ ∈ M1', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      M2' ⊆ L2 L → (∀ e ∈ M2', Disjoint e (supp L c3 c2)) → (∀ e₁ ∈ M2', ∀ e₂ ∈ M2', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      M3' ⊆ L2 L → (∀ e ∈ M3', Disjoint e (supp L c3 c3')) → (∀ e₁ ∈ M3', ∀ e₂ ∈ M3', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      (M0 ⊆ M0') → (M1 ⊆ M1') →
      (∀ r ∈ R1, r ∈ M0'.biUnion id ∨ r ∈ M1'.biUnion id ∨ r ∈ M2'.biUnion id ∨ r ∈ M3'.biUnion id) →
      ∃ N : Fin 4 → Finset (Finset (Fin 12)),
        (∀ c, N c ⊆ L2 L) ∧ (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N c).biUnion id) := by
    intro M0' M1' M2' M3' h0L h0S h0M h1L h1S h1M h2L h2S h2M h3L h3S h3M hsub0 hsub1 hR1cov
    let N : Fin 4 → Finset (Finset (Fin 12)) := fun c =>
      if c = c0 then M0' else if c = c1 then M1' else if c = c2 then M2' else M3'
    have hfin4 : ∀ c : Fin 4, c ≠ c0 → c ≠ c1 → c ≠ c2 → c = c3' := by
      intro c h0 h1 h2
      rcases fin4_exhaust c0 c1 c2 c3' hc1_0.symm hc20.symm hc30.symm hc21.symm hc31.symm hc23 c with rfl | rfl | rfl | rfl
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · rfl
    refine ⟨N, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp [N]; split_ifs
      · exact h0L
      · exact h1L
      · exact h2L
      · exact h3L
    · intro c e he; dsimp [N] at he; split_ifs at he with h0 h1 h2
      · subst h0; exact h0S e he
      · subst h1; exact h1S e he
      · subst h2; exact h2S e he
      · rw [hfin4 c h0 h1 h2]; exact h3S e he
    · intro c; dsimp [N]; split_ifs
      · exact h0M
      · exact h1M
      · exact h2M
      · exact h3M
    · intro v hv9
      by_cases hvR1 : v ∈ R1
      · rcases hR1cov v hvR1 with h0 | h1 | h2 | h3
        · exact ⟨c0, by dsimp [N]; exact h0⟩
        · exact ⟨c1, by dsimp [N]; rw [if_neg hc1_0, if_pos rfl]; exact h1⟩
        · exact ⟨c2, by dsimp [N]; rw [if_neg hc20, if_neg hc21, if_pos rfl]; exact h2⟩
        · exact ⟨c3', by dsimp [N]; rw [if_neg hc30, if_neg hc31, if_neg hc23.symm]; exact h3⟩
      · rcases hcov_rest v hv9 hvR1 with h0 | h1
        · obtain ⟨e, he, hve⟩ := 𝒞.mp                  h0
          exact ⟨c0, by dsimp [N]; exact 𝒞.mpr                  ⟨e, hsub0 he, hve⟩⟩
        · obtain ⟨e, he, hve⟩ := 𝒞.mp                  h1
          exact ⟨c1, by dsimp [N]; rw [if_neg hc1_0, if_pos rfl]; exact 𝒞.mpr                  ⟨e, hsub1 he, hve⟩⟩
  have hM0_S : ∀ e ∈ M0, Disjoint e (supp L c3 c0) := fun e he => by
    rw [𝒦                   ]; intro z hze hzS; exact (𝒢.mp                (hM0_U0 e he hze)).2 hzS
  have hM1_S : ∀ e ∈ M1, Disjoint e (supp L c3 c1) := fun e he => by
    rw [𝒦                   ]; intro z hze hzS; exact hU1_not1 z (hM1_U1 e he hze) hzS
  -- Split Subcase A (cstar = c0) vs Subcase B (cstar ≠ c0)
  by_cases hcs0 : cstar = c0
  · -- Subcase A: cstar = c0, so BOTH c2 and c3' are completely unused and ≠ cstar!
    have h2pos := hfree_pos c2 (hcs0 ▸ hc20)
    have h3pos := hfree_pos c3' (hcs0 ▸ hc30)
    by_cases hR1_le2 : R1.card ≤ 2
    · -- Split R1 into {r0} (covered by c2) and R1.erase r0 (card ≤ 1, covered by c3')
      obtain ⟨r0, hr0⟩ := hR1_ne
      obtain ⟨M2, hM2L, hM2S, hM2M, hM2cov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
        hBvL3 (𝒾.mpr                           (hR1_Bv hr0)) (𝒾.mpr                           (hR1_V9 hr0))
        (hcs0 ▸ hc20) (Subset.refl _) (by rw [𝓁                    ]; exact h2pos)
      obtain ⟨M3, hM3L, hM3S, hM3M, hM3cov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
        hBvL3 ((𝓅                   r0 R1).trans hR1_Bv) ((𝓅                   r0 R1).trans hR1_V9)
        (hcs0 ▸ hc30) (Subset.refl _) (by have := 𝒲                         hr0; omega)
      exact hpack4 M0 M1 M2 M3 hM0_L2 hM0_S hM0_disj hM1_L2 hM1_S hM1_disj
        hM2L hM2S hM2M hM3L hM3S hM3M (Subset.refl _) (Subset.refl _) (fun r hr => by
          by_cases hrr0 : r = r0
          · exact Or.inr (Or.inr (Or.inl (hM2cov (hrr0 ▸ 𝒸                         r0))))
          · exact Or.inr (Or.inr (Or.inr (hM3cov (𝒿.mpr                ⟨hrr0, hr⟩)))))
    · -- R1.card = 3, so R1 = Bv ⊆ V9! One of c2, c3' has ≥ 2 free vertices outside Bv!
      have hR13 : R1.card = 3 := by omega
      have hBv9 : Bv ⊆ V9 L := (𝒵                              hR1_Bv (by omega)) ▸ hR1_V9
      have hor_ge2 : 2 ≤ (freeSet L c3 c2 \ Bv).card ∨ 2 ≤ (freeSet L c3 c3' \ Bv).card := by
        by_contra hnot; push Not at hnot
        have h1 : (freeSet L c3 c2 \ Bv).card = 1 := by omega
        have hc2_cs : c2 ≠ c3 ⟨Bv, hBvL3⟩ := by change c2 ≠ cstar; rw [hcs0]; exact hc20
        have hc3_cs : c3' ≠ c3 ⟨Bv, hBvL3⟩ := by change c3' ≠ cstar; rw [hcs0]; exact hc30
        obtain ⟨_, _, _, hsp, _⟩ := sparse_of_full_v9_triple_one_free L hsize hlin hcov hle5 hw12 hno3 c3 hc3
          hBvL3 hBv3 hBv9 hc2_cs h1
        have := (hsp c3' hc3_cs hc23.symm).2
        omega
      obtain ⟨r0, hr0⟩ := hR1_ne
      rcases hor_ge2 with h2ge2 | h3ge2
      · obtain ⟨M2, hM2L, hM2S, hM2M, hM2cov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
          hBvL3 ((𝓅                   r0 R1).trans hR1_Bv) ((𝓅                   r0 R1).trans hR1_V9)
          (hcs0 ▸ hc20) (Subset.refl _) (by have := 𝒲                         hr0; omega)
        obtain ⟨M3, hM3L, hM3S, hM3M, hM3cov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
          hBvL3 (𝒾.mpr                           (hR1_Bv hr0)) (𝒾.mpr                           (hR1_V9 hr0))
          (hcs0 ▸ hc30) (Subset.refl _) (by rw [𝓁                    ]; exact h3pos)
        exact hpack4 M0 M1 M2 M3 hM0_L2 hM0_S hM0_disj hM1_L2 hM1_S hM1_disj
          hM2L hM2S hM2M hM3L hM3S hM3M (Subset.refl _) (Subset.refl _) (fun r hr => by
            by_cases hrr0 : r = r0
            · exact Or.inr (Or.inr (Or.inr (hM3cov (hrr0 ▸ 𝒸                         r0))))
            · exact Or.inr (Or.inr (Or.inl (hM2cov (𝒿.mpr                ⟨hrr0, hr⟩)))))
      · obtain ⟨M2, hM2L, hM2S, hM2M, hM2cov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
          hBvL3 (𝒾.mpr                           (hR1_Bv hr0)) (𝒾.mpr                           (hR1_V9 hr0))
          (hcs0 ▸ hc20) (Subset.refl _) (by rw [𝓁                    ]; exact h2pos)
        obtain ⟨M3, hM3L, hM3S, hM3M, hM3cov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
          hBvL3 ((𝓅                   r0 R1).trans hR1_Bv) ((𝓅                   r0 R1).trans hR1_V9)
          (hcs0 ▸ hc30) (Subset.refl _) (by have := 𝒲                         hr0; omega)
        exact hpack4 M0 M1 M2 M3 hM0_L2 hM0_S hM0_disj hM1_L2 hM1_S hM1_disj
          hM2L hM2S hM2M hM3L hM3S hM3M (Subset.refl _) (Subset.refl _) (fun r hr => by
            by_cases hrr0 : r = r0
            · exact Or.inr (Or.inr (Or.inl (hM2cov (hrr0 ▸ 𝒸                         r0))))
            · exact Or.inr (Or.inr (Or.inr (hM3cov (𝒿.mpr                ⟨hrr0, hr⟩)))))
  · -- Subcase B: cstar ≠ c0 and cstar ≠ c1, so cstar ∈ {c2, c3'}!
    -- Let cu be the unused color in {c2, c3'} \ {cstar}.
    have hcs_in : cstar = c2 ∨ cstar = c3' := by
      rcases fin4_exhaust c0 c1 c2 c3' hc1_0.symm hc20.symm hc30.symm hc21.symm hc31.symm hc23 cstar with h | h | h | h
      · exact (hcs0 h).elim
      · exact (hcstar_ne1 h).elim
      · exact Or.inl h
      · exact Or.inr h
    -- R1 ⊆ R0 (so R1 is disjoint from BOTH M0.biUnion id and M1.biUnion id!)
    have hR1_R0 : R1 ⊆ R0 := by
      intro r hr
      rcases 𝓃.mp                (𝒢.mp                hr).1 with h0 | hR
      · exfalso
        have hr9 : deg2 L r = 9 := (𝒜.mp                 (hR1_V9 hr)).2
        obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L r)
        exact hcs0 ((hq cstar ((mem_supp_iff L c3 cstar r).mpr ⟨Bv, hBvL3, hR1_Bv hr, rfl⟩)).trans (hq c0 (𝒬.mp                h0).2).symm)
      · exact hR
    have hR1_disj_M0 : Disjoint R1 (M0.biUnion id) := by
      rw [𝒦                   ]; intro z hz1 hz0; exact (𝒢.mp                (hR1_R0 hz1)).2 hz0
    have hR1_disj_M1 : Disjoint R1 (M1.biUnion id) := by
      rw [𝒦                   ]; intro z hz1 hzM1; exact (𝒢.mp                hz1).2 hzM1
    -- Helper: pack (M0', M1', Mu) where cu ∈ {c2, c3'} and cu ≠ cstar
    have hsolve_cu : ∀ (cu : Fin 4), (cu = c2 ∨ cu = c3') → cu ≠ cstar →
        ∃ N : Fin 4 → Finset (Finset (Fin 12)),
          (∀ c, N c ⊆ L2 L) ∧ (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
          (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N c).biUnion id) := by
      intro cu hcu_or hcu_ne
      have hcu0 : cu ≠ c0 := by rcases hcu_or with rfl | rfl <;> assumption
      have hcu1 : cu ≠ c1 := by rcases hcu_or with rfl | rfl <;> assumption
      have hpack_cu : ∀ (M0' M1' Mu : Finset (Finset (Fin 12))),
          M0' ⊆ L2 L → (∀ e ∈ M0', Disjoint e (supp L c3 c0)) → (∀ e₁ ∈ M0', ∀ e₂ ∈ M0', e₁ ≠ e₂ → Disjoint e₁ e₂) →
          M1' ⊆ L2 L → (∀ e ∈ M1', Disjoint e (supp L c3 c1)) → (∀ e₁ ∈ M1', ∀ e₂ ∈ M1', e₁ ≠ e₂ → Disjoint e₁ e₂) →
          Mu ⊆ L2 L → (∀ e ∈ Mu, Disjoint e (supp L c3 cu)) → (∀ e₁ ∈ Mu, ∀ e₂ ∈ Mu, e₁ ≠ e₂ → Disjoint e₁ e₂) →
          M0 ⊆ M0' → M1 ⊆ M1' →
          (∀ r ∈ R1, r ∈ M0'.biUnion id ∨ r ∈ M1'.biUnion id ∨ r ∈ Mu.biUnion id) →
          ∃ N : Fin 4 → Finset (Finset (Fin 12)),
            (∀ c, N c ⊆ L2 L) ∧ (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
            (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
            (∀ v ∈ V9 L, ∃ c : Fin 4, v ∈ (N c).biUnion id) := by
        intro M0' M1' Mu h0L h0S h0M h1L h1S h1M huL huS huM hs0 hs1 hcovR
        rcases hcu_or with rfl | rfl
        · exact hpack4 M0' M1' Mu ∅ h0L h0S h0M h1L h1S h1M huL huS huM
            (𝓇                   _) (fun _ h => (𝒳                   _ h).elim) (fun _ h => (𝒳                   _ h).elim)
            hs0 hs1 (fun r hr => by rcases hcovR r hr with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
        · exact hpack4 M0' M1' ∅ Mu h0L h0S h0M h1L h1S h1M
            (𝓇                   _) (fun _ h => (𝒳                   _ h).elim) (fun _ h => (𝒳                   _ h).elim)
            huL huS huM hs0 hs1 (fun r hr => by rcases hcovR r hr with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))
      have hfu_pos := hfree_pos cu hcu_ne
      by_cases hle : R1.card ≤ (freeSet L c3 cu \ Bv).card
      · obtain ⟨Mu, hMuL, hMuS, hMuM, hMucov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
          hBvL3 hR1_Bv hR1_V9 hcu_ne (Subset.refl _) hle
        exact hpack_cu M0 M1 Mu hM0_L2 hM0_S hM0_disj hM1_L2 hM1_S hM1_disj hMuL hMuS hMuM
          (Subset.refl _) (Subset.refl _) (fun r hr => Or.inr (Or.inr (hMucov hr)))
      · -- R1.card > (freeSet cu \ Bv).card ≥ 1, so R1.card ∈ {2, 3} and (freeSet cu \ Bv).card ∈ {1, 2}!
        -- Helper: extend M0 (or M1) by adding a disjoint matching Mext on Rsub ⊆ R1 into (freeSet c \ Bv) \ V(Mc)
        have hext0 : ∀ (Rsub : Finset (Fin 12)), Rsub ⊆ R1 → Rsub.card ≤ ((freeSet L c3 c0 \ Bv) \ M0.biUnion id).card →
            ∃ M0' : Finset (Finset (Fin 12)),
              M0' ⊆ L2 L ∧ (∀ e ∈ M0', Disjoint e (supp L c3 c0)) ∧
              (∀ e₁ ∈ M0', ∀ e₂ ∈ M0', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ M0 ⊆ M0' ∧ Rsub ⊆ M0'.biUnion id := by
          intro Rsub hRsub hcard
          obtain ⟨Me, hMeL, hMeS, hMeM, hMecov, hMeV⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
            hBvL3 (hRsub.trans hR1_Bv) (hRsub.trans hR1_V9) (Ne.symm hcs0) 𝓈                   hcard
          refine ⟨M0 ∪ Me, 𝓥                   hM0_L2 hMeL, fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_,
            𝓨                       , fun z hz => ?_⟩
          · rcases 𝓃.mp                he with h | h
            · exact hM0_S e h
            · exact hMeS e h
          · have hdisjV : ∀ e1 ∈ M0, ∀ e2 ∈ Me, Disjoint e1 e2 := by
              intro e1 he1 e2 he2; rw [𝒦                   ]; intro z hz1 hz2
              rcases 𝓃.mp                (hMeV (𝒞.mpr                  ⟨e2, he2, hz2⟩)) with hR | hF
              · exact 𝒦.mp                    hR1_disj_M0 (hRsub hR) (𝒞.mpr                  ⟨e1, he1, hz1⟩)
              · exact (𝒢.mp                hF).2 (𝒞.mpr                  ⟨e1, he1, hz1⟩)
            rcases 𝓃.mp                he₁ with h1 | h1 <;> rcases 𝓃.mp                he₂ with h2 | h2
            · exact hM0_disj e₁ h1 e₂ h2 hne
            · exact hdisjV e₁ h1 e₂ h2
            · exact (hdisjV e₂ h2 e₁ h1).symm
            · exact hMeM e₁ h1 e₂ h2 hne
          · obtain ⟨e, he, hze⟩ := 𝒞.mp                  (hMecov hz)
            exact 𝒞.mpr                  ⟨e, 𝓉                      _ he, hze⟩
        have hext1 : ∀ (Rsub : Finset (Fin 12)), Rsub ⊆ R1 → Rsub.card ≤ ((freeSet L c3 c1 \ Bv) \ M1.biUnion id).card →
            ∃ M1' : Finset (Finset (Fin 12)),
              M1' ⊆ L2 L ∧ (∀ e ∈ M1', Disjoint e (supp L c3 c1)) ∧
              (∀ e₁ ∈ M1', ∀ e₂ ∈ M1', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ M1 ⊆ M1' ∧ Rsub ⊆ M1'.biUnion id := by
          intro Rsub hRsub hcard
          obtain ⟨Me, hMeL, hMeS, hMeM, hMecov, hMeV⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
            hBvL3 (hRsub.trans hR1_Bv) (hRsub.trans hR1_V9) hcstar_ne1.symm 𝓈                   hcard
          refine ⟨M1 ∪ Me, 𝓥                   hM1_L2 hMeL, fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_,
            𝓨                       , fun z hz => ?_⟩
          · rcases 𝓃.mp                he with h | h
            · exact hM1_S e h
            · exact hMeS e h
          · have hdisjV : ∀ e1 ∈ M1, ∀ e2 ∈ Me, Disjoint e1 e2 := by
              intro e1 he1 e2 he2; rw [𝒦                   ]; intro z hz1 hz2
              rcases 𝓃.mp                (hMeV (𝒞.mpr                  ⟨e2, he2, hz2⟩)) with hR | hF
              · exact 𝒦.mp                    hR1_disj_M1 (hRsub hR) (𝒞.mpr                  ⟨e1, he1, hz1⟩)
              · exact (𝒢.mp                hF).2 (𝒞.mpr                  ⟨e1, he1, hz1⟩)
            rcases 𝓃.mp                he₁ with h1 | h1 <;> rcases 𝓃.mp                he₂ with h2 | h2
            · exact hM1_disj e₁ h1 e₂ h2 hne
            · exact hdisjV e₁ h1 e₂ h2
            · exact (hdisjV e₂ h2 e₁ h1).symm
            · exact hMeM e₁ h1 e₂ h2 hne
          · obtain ⟨e, he, hze⟩ := 𝒞.mp                  (hMecov hz)
            exact 𝒞.mpr                  ⟨e, 𝓉                      _ he, hze⟩
        -- Helper: if R1.card = (freeSet cu \ Bv).card + 1, we only need 1 free vertex in c0\M0 or c1\M1!
        by_cases hdiff1 : R1.card = (freeSet L c3 cu \ Bv).card + 1
        · have hex_one : ((freeSet L c3 c0 \ Bv) \ M0.biUnion id).Nonempty ∨
              ((freeSet L c3 c1 \ Bv) \ M1.biUnion id).Nonempty := by
            by_contra hnot; push Not at hnot
            obtain ⟨hnot0, hnot1⟩ := hnot
            have hsub0 : freeSet L c3 c0 \ Bv ⊆ M0.biUnion id := fun z hz => by
              by_contra hzm
              have hm : z ∈ (freeSet L c3 c0 \ Bv) \ M0.biUnion id := 𝒢.mpr                ⟨hz, hzm⟩
              rw [hnot0] at hm; exact 𝒳                   _ hm
            have hsub1 : freeSet L c3 c1 \ Bv ⊆ M1.biUnion id := fun z hz => by
              by_contra hzm
              have hm : z ∈ (freeSet L c3 c1 \ Bv) \ M1.biUnion id := 𝒢.mpr                ⟨hz, hzm⟩
              rw [hnot1] at hm; exact 𝒳                   _ hm
            -- Pick w0 ∈ freeSet c0 \ Bv ⊆ M0.biUnion id
            obtain ⟨w0, hw0⟩ := 𝒶.mp               (hfree_pos c0 (Ne.symm hcs0))
            have hw0_M0 : w0 ∈ M0.biUnion id := hsub0 hw0
            obtain ⟨e0, he0, hw0_e0⟩ := 𝒞.mp                  hw0_M0
            obtain ⟨x, y, hxy, rfl⟩ := 𝓌.mp                  (𝒜.mp                 (hM0_L2 he0)).2
            have hw0_partner : ∃ w0', w0' ≠ w0 ∧ w0' ∈ M0.biUnion id := by
              simp only [id_eq, 𝒩                , 𝒥                   ] at hw0_e0
              rcases hw0_e0 with rfl | rfl
              · exact ⟨y, hxy.symm, 𝒞.mpr                  ⟨{w0, y}, he0, by simp⟩⟩
              · exact ⟨x, hxy, 𝒞.mpr                  ⟨{x, w0}, he0, by simp⟩⟩
            obtain ⟨w0', hw0'_ne, hw0'_M0⟩ := hw0_partner
            -- Every z ∈ freeSet c0 \ Bv is in M0.biUnion id (hence V9, ∉ M1.biUnion id, so ∈ S c1, so ∈ freeSet cu \ Bv!)
            have h0_to_u : ∀ z ∈ freeSet L c3 c0 \ Bv, z ∈ supp L c3 c1 ∧ z ∈ freeSet L c3 cu \ Bv := by
              intro z hz
              have hzM0 : z ∈ M0.biUnion id := hsub0 hz
              have hzU0 : z ∈ U0 := by
                obtain ⟨e, he, hze⟩ := 𝒞.mp                  hzM0; exact hM0_U0 e he hze
              have hz9 : deg2 L z = 9 := (𝒜.mp                 (𝒢.mp                hzU0).1).2
              have hzNotM1 : z ∉ M1.biUnion id := fun hm => by
                obtain ⟨e, he, hze⟩ := 𝒞.mp                  hm
                exact 𝒦.mp                    hU1_disj_M0 (hM1_U1 e he hze) hzM0
              have hzS1 : z ∈ supp L c3 c1 := by
                by_contra hnot1
                exact hzNotM1 (hsub1 (𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hnot1⟩, (𝒢.mp                hz).2⟩))
              have hzNotSu : z ∉ supp L c3 cu := fun hzu => by
                obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L z)
                exact hcu1 ((hq cu hzu).trans (hq c1 hzS1).symm)
              exact ⟨hzS1, 𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hzNotSu⟩, (𝒢.mp                hz).2⟩⟩
            by_cases hR12 : R1.card = 2
            · -- (freeSet cu \ Bv).card = 1, so freeSet cu \ Bv = {w0}
              have hfu1 : (freeSet L c3 cu \ Bv).card = 1 := by omega
              have hfu_eq : freeSet L c3 cu \ Bv = {w0} := by
                obtain ⟨z, hz⟩ := 𝓂.mp                  hfu1
                have hm : w0 ∈ ({z} : Finset (Fin 12)) := hz ▸ (h0_to_u w0 hw0).2
                rw [hz, 𝒥.mp                    hm]
              have hw0'_Bv : w0' ∈ Bv := by
                by_contra hnotBv
                have hw0'_U0 : w0' ∈ U0 := by
                  obtain ⟨e, he, hze⟩ := 𝒞.mp                  hw0'_M0; exact hM0_U0 e he hze
                have hw0'_f0 : w0' ∈ freeSet L c3 c0 \ Bv :=
                  𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, (𝒢.mp                hw0'_U0).2⟩, hnotBv⟩
                have hm := (h0_to_u w0' hw0'_f0).2
                rw [hfu_eq, 𝒥                   ] at hm
                exact hw0'_ne hm
              -- Now R1 ∪ {w0'} = Bv ⊆ V9! And freeSet c0 \ Bv ⊆ {w0}, so (freeSet c0 \ Bv).card = 1!
              have hw0'_V9 : w0' ∈ V9 L := by
                obtain ⟨e, he, hze⟩ := 𝒞.mp                  hw0'_M0; exact (𝒢.mp                (hM0_U0 e he hze)).1
              have hw0'_notR1 : w0' ∉ R1 := fun h => 𝒦.mp                    hR1_disj_M0 h hw0'_M0
              have hBv_eq : insert w0' R1 = Bv := 𝒵                             
                (𝓓                    hw0'_Bv hR1_Bv) (by rw [𝒽                            hw0'_notR1, hR12, hBv3])
              have hBv9 : Bv ⊆ V9 L := hBv_eq ▸ 𝓓                    hw0'_V9 hR1_V9
              obtain ⟨_, _, _, hsp, _⟩ := sparse_of_full_v9_triple_one_free L hsize hlin hcov hle5 hw12 hno3 c3 hc3
                hBvL3 hBv3 hBv9 hcu_ne hfu1
              have h0_ge6 := (hsp c0 (Ne.symm hcs0) hcu0.symm).2
              have h0_le1 : (freeSet L c3 c0 \ Bv).card ≤ 1 := by
                have hsub : freeSet L c3 c0 \ Bv ⊆ freeSet L c3 cu \ Bv := fun z hz => (h0_to_u z hz).2
                exact (𝒱                   hsub).trans (by omega)
              omega
            · -- R1.card = 3 and (freeSet cu \ Bv).card = 2!
              have hR13 : R1.card = 3 := by omega
              have hfu2 : (freeSet L c3 cu \ Bv).card = 2 := by omega
              have hR1_eq_Bv : R1 = Bv := 𝒵                              hR1_Bv (by omega)
              have hw0'_notBv : w0' ∉ Bv := fun h => 𝒦.mp                    hR1_disj_M0 (hR1_eq_Bv.symm ▸ h) hw0'_M0
              have hw0'_f0 : w0' ∈ freeSet L c3 c0 \ Bv := by
                obtain ⟨e, he, hze⟩ := 𝒞.mp                  hw0'_M0
                exact 𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, (𝒢.mp                (hM0_U0 e he hze)).2⟩, hw0'_notBv⟩
              -- Pick w1 ∈ freeSet c1 \ Bv ⊆ M1.biUnion id!
              obtain ⟨w1, hw1⟩ := 𝒶.mp               (hfree_pos c1 hcstar_ne1.symm)
              have hw1_M1 : w1 ∈ M1.biUnion id := hsub1 hw1
              have hw1_U1 : w1 ∈ U1 := by
                obtain ⟨e, he, hze⟩ := 𝒞.mp                  hw1_M1; exact hM1_U1 e he hze
              -- Since R0 ⊆ Bv = R1 (else r ∈ R0 \ Bv has edge to Bv? Wait: R0 is in 1 block Br, and R1 ⊆ R0 so Br = Bv, so R0 ⊆ Bv = R1!)
              have hR0_eq_R1 : R0 = R1 := by
                obtain ⟨Br, hBrL3, hBr3, hR0_Br⟩ := indep_v9_in_single_block L hsize hlin hcov hw12 hR0_V9 hM0_max
                  (hR1_ne.mono hR1_R0)
                obtain ⟨r, hr⟩ := hR1_ne
                have hr9 : deg2 L r = 9 := (𝒜.mp                 (hR1_V9 hr)).2
                obtain ⟨_, _, _, _, huniq⟩ := deg_ge8_unique L hsize hlin hcov hw12 (by omega : 8 ≤ deg2 L r)
                have hBeq : Br = Bv := (huniq Br hBrL3 (hR0_Br (hR1_R0 hr))).trans (huniq Bv hBvL3 (hR1_Bv hr)).symm
                exact 𝒵                              hR1_R0 (by have := 𝒱                   (hBeq ▸ hR0_Br); omega) |>.symm
              have hw1_notR0 : w1 ∉ R0 := fun h => 𝒦.mp                    hR1_disj_M1 (hR0_eq_R1 ▸ h) hw1_M1
              have hw1_S0 : w1 ∈ V9 L ∩ supp L c3 c0 := (𝓃.mp                hw1_U1).resolve_right hw1_notR0
              have hw19 : deg2 L w1 = 9 := (𝒜.mp                 (𝒬.mp                hw1_S0).1).2
              have hw1_notSu : w1 ∉ supp L c3 cu := fun hzu => by
                obtain ⟨_, _, hq⟩ := unique_color_of_deg_ge8 L hsize hlin hcov hw12 c3 (by omega : 8 ≤ deg2 L w1)
                exact hcu0 ((hq cu hzu).trans (hq c0 (𝒬.mp                hw1_S0).2).symm)
              have hw1_fu : w1 ∈ freeSet L c3 cu \ Bv :=
                𝒢.mpr                ⟨𝒢.mpr                ⟨𝒪               _, hw1_notSu⟩, (𝒢.mp                hw1).2⟩
              have hw1_ne0 : w1 ≠ w0 := fun h => by
                subst h; exact (𝒢.mp                (𝒢.mp                hw0).1).2 (𝒬.mp                hw1_S0).2
              have hw1_ne0' : w1 ≠ w0' := fun h => by
                subst h; exact (𝒢.mp                (𝒢.mp                hw0'_f0).1).2 (𝒬.mp                hw1_S0).2
              -- w0, w0', w1 are 3 distinct vertices in freeSet cu \ Bv (card 2)!
              have hsub3 : ({w0, w0', w1} : Finset (Fin 12)) ⊆ freeSet L c3 cu \ Bv := by
                intro z hz; simp at hz; rcases hz with rfl | rfl | rfl
                · exact (h0_to_u z hw0).2
                · exact (h0_to_u z hw0'_f0).2
                · exact hw1_fu
              have h3 : ({w0, w0', w1} : Finset (Fin 12)).card = 3 := by
                rw [𝒽                            (by simp [hw0'_ne.symm, hw1_ne0.symm]),
                  𝓀                hw1_ne0'.symm]
              have := 𝒱                   hsub3
              omega
          obtain ⟨r0, hr0⟩ := hR1_ne
          obtain ⟨Mu, hMuL, hMuS, hMuM, hMucov, _⟩ := matching_from_v9_block L hsize hlin hcov hw12 c3
            hBvL3 ((𝓅                   r0 R1).trans hR1_Bv) ((𝓅                   r0 R1).trans hR1_V9)
            hcu_ne (Subset.refl _) (by have := 𝒲                         hr0; omega)
          rcases hex_one with h0ne | h1ne
          · obtain ⟨M0', h0L, h0S, h0M, hs0, h0cov⟩ := hext0 {r0} (𝒾.mpr                           hr0)
              (by rw [𝓁                    ]; exact 𝒶.mpr               h0ne)
            exact hpack_cu M0' M1 Mu h0L h0S h0M hM1_L2 hM1_S hM1_disj hMuL hMuS hMuM hs0 (Subset.refl _)
              (fun r hr => by
                by_cases h : r = r0
                · exact Or.inl (h0cov (h ▸ 𝒸                         r0))
                · exact Or.inr (Or.inr (hMucov (𝒿.mpr                ⟨h, hr⟩))))
          · obtain ⟨M1', h1L, h1S, h1M, hs1, h1cov⟩ := hext1 {r0} (𝒾.mpr                           hr0)
              (by rw [𝓁                    ]; exact 𝒶.mpr               h1ne)
            exact hpack_cu M0 M1' Mu hM0_L2 hM0_S hM0_disj h1L h1S h1M hMuL hMuS hMuM (Subset.refl _) hs1
              (fun r hr => by
                by_cases h : r = r0
                · exact Or.inr (Or.inl (h1cov (h ▸ 𝒸                         r0)))
                · exact Or.inr (Or.inr (hMucov (𝒿.mpr                ⟨h, hr⟩))))
        · -- Remaining case: R1.card = 3 and (freeSet cu \ Bv).card = 1!
          have hR13 : R1.card = 3 := by omega
          have hfu1 : (freeSet L c3 cu \ Bv).card = 1 := by omega
          have hR1_eq_Bv : R1 = Bv := 𝒵                              hR1_Bv (by omega)
          have hBv9 : Bv ⊆ V9 L := hR1_eq_Bv ▸ hR1_V9
          obtain ⟨_, _, _, hsp, hV9_le3⟩ := sparse_of_full_v9_triple_one_free L hsize hlin hcov hle5 hw12 hno3 c3 hc3
            hBvL3 hBv3 hBv9 hcu_ne hfu1
          have h0_ge6 := (hsp c0 (Ne.symm hcs0) hcu0.symm).2
          have hM0_sub : M0.biUnion id ⊆ V9 L \ Bv := by
            intro z hz
            obtain ⟨e, he, hze⟩ := 𝒞.mp                  hz
            have hzU0 := hM0_U0 e he hze
            exact 𝒢.mpr                ⟨(𝒢.mp                hzU0).1,
              fun hBv => 𝒦.mp                    hR1_disj_M0 (hR1_eq_Bv.symm ▸ hBv) hz⟩
          have hM0_le3 : (M0.biUnion id).card ≤ 3 := (𝒱                   hM0_sub).trans hV9_le3
          have havail : 3 ≤ ((freeSet L c3 c0 \ Bv) \ M0.biUnion id).card := by
            have hsd : (freeSet L c3 c0 \ Bv) \ M0.biUnion id =
                (freeSet L c3 c0 \ Bv) \ ((freeSet L c3 c0 \ Bv) ∩ M0.biUnion id) := by
              ext z; simp only [𝒢               , 𝒬               ]; tauto
            have h2 := 𝒻                           (𝓋                        (s₁ := freeSet L c3 c0 \ Bv) (s₂ := M0.biUnion id))
            have hle' : ((freeSet L c3 c0 \ Bv) ∩ M0.biUnion id).card ≤ (M0.biUnion id).card :=
              𝒱                   𝓒                        
            rw [hsd, h2]; omega
          obtain ⟨M0', h0L, h0S, h0M, hs0, h0cov⟩ := hext0 R1 (Subset.refl _) (by omega)
          exact hpack_cu M0' M1 ∅ h0L h0S h0M hM1_L2 hM1_S hM1_disj
            (𝓇                   _) (fun _ h => (𝒳                   _ h).elim) (fun _ h => (𝒳                   _ h).elim)
            hs0 (Subset.refl _) (fun r hr => Or.inl (h0cov hr))
    rcases hcs_in with rfl | rfl
    · exact hsolve_cu c3' (Or.inr rfl) hc23.symm
    · exact hsolve_cu c2 (Or.inl rfl) hc23

/- ### Main Theorem for `H1` -/

theorem solve_H1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro L hsize hlin hcov hle5 hex4 _ _ _ _ hw12 _ hno3 h4col _
  obtain ⟨c3, hc3⟩ := h4col
  -- Case 1 (Regime 1): some v ∈ V9 has ≥ 2 blocked colors c1 ≠ c2 (≠ c(v))
  by_cases hR1 : ∃ v ∈ V9 L, ∃ (B : Finset (Fin 12)) (hBL3 : B ∈ L3 L), v ∈ B ∧ B.card = 3 ∧
      ∃ c1 c2 : Fin 4, c1 ≠ c3 ⟨B, hBL3⟩ ∧ c2 ≠ c3 ⟨B, hBL3⟩ ∧ c1 ≠ c2 ∧
        𝒯           \ B ⊆ supp L c3 c1 ∧ 𝒯           \ B ⊆ supp L c3 c2
  · obtain ⟨v, hv9, B, hBL3, hvB, hB3, c1, c2, hc1, hc2, hc12, hblk1, hblk2⟩ := hR1
    exact close_regime1_12 L hsize hlin hcov hle5 hex4 hw12 hno3 c3 hc3 hv9 hBL3 hvB hB3 hc1 hc2 hc12 hblk1 hblk2
  · -- Regime 2: every v ∈ V9 has ≤ 1 blocked color
    by_cases hR2a : ∃ v ∈ V9 L, ∃ (B : Finset (Fin 12)) (hBL3 : B ∈ L3 L), v ∈ B ∧ B.card = 3 ∧
        ∃ cb : Fin 4, cb ≠ c3 ⟨B, hBL3⟩ ∧ 𝒯           \ B ⊆ supp L c3 cb
    · obtain ⟨v, hv9, B, hBL3, hvB, hB3, cb, hcb, hblk⟩ := hR2a
      have hnot_r1 : ∀ c : Fin 4, c ≠ c3 ⟨B, hBL3⟩ → c ≠ cb → ¬ (𝒯           \ B ⊆ supp L c3 c) :=
        fun c hc hccb hblkc => hR1 ⟨v, hv9, B, hBL3, hvB, hB3, cb, c, hcb, hc, hccb.symm, hblk, hblkc⟩
      obtain ⟨N, hNL2, hNS, hNM, hNcov⟩ :=
        exists_v9_cover_regime2a L hsize hlin hcov hle5 hex4 hw12 hno3 c3 hc3 hv9 hBL3 hvB hB3 hcb hblk hnot_r1
      exact color_of_v9_cover_12 L hsize hlin hcov hw12 c3 hc3 N hNL2 hNS hNM hNcov
    · -- Regime 2b: every v ∈ V9 has 0 blocked colors
      have hno_blk : ∀ v ∈ V9 L, ∀ (B : Finset (Fin 12)) (hBL3 : B ∈ L3 L), v ∈ B → ∀ c : Fin 4, c ≠ c3 ⟨B, hBL3⟩ →
          ¬ (𝒯           \ B ⊆ supp L c3 c) := by
        intro v hv9 B hBL3 hvB c hc hblk
        have hv_deg9 : deg2 L v = 9 := (𝒜.mp                 hv9).2
        have hB3 : B.card = 3 := by
          have hsum : B.card + deg2 L v = 12 :=
            (E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v (by change 8 ≤ deg2 L v; omega)).2 B hBL3 hvB
          omega
        exact hR2a ⟨v, hv9, B, hBL3, hvB, hB3, c, hc, hblk⟩
      obtain ⟨N, hNL2, hNS, hNM, hNcov⟩ :=
        exists_v9_cover_regime2b L hsize hlin hcov hle5 hw12 hno3 c3 hc3 hno_blk
      exact color_of_v9_cover_12 L hsize hlin hcov hw12 c3 hc3 N hNL2 hNS hNM hNcov

end E19H3R1H1Proof

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 :=
  E19H3R1H1Proof.solve_H1
