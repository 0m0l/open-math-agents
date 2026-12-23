import OMAReductions.R_wp_frankl_conjecture_R2_H2_R1
import Mathlib

/-!
Frankl's Union-Closed Sets Conjecture (`OMA.R_wp_frankl_conjecture_R2_H2_R1.H1`):
Small `3`-set families (`F.card ≤ 6`), fixed-core fiber injectivity foundations, and decomposition
into the Renaud (1991) / Poonen (1992) `3`-set regimes (`H1`) versus the residual `7 ≤ F.card`
regime (`H2`).

1. Fixed-core union and difference injectivity (`injOn_union_of_inter_eq`, `injOn_diff_of_inter_eq`)
   and singleton-free `3`-set non-absorption (`union_three_ne_self_of_no_singleton`), providing the
   combinatorial foundations for `3`-element and `4`-element Venn-slice and base-fiber arguments.
2. Unconditional proof of Frankl's conjecture for all union-closed families of cardinality
   `5 ≤ F.card ≤ 6` containing a `3`-element set `{x, y, z}` whenever at least two members of `F`
   are disjoint from `{x, y, z}` (`small_three_set_frankl_le_six`): via the maximum nonempty member
   `M` of the disjoint subfamily `F₀`, either `2 ≤ F₀_pos.card` yields four distinct sets
   `{D, M, D ∪ {x, y, z}, M ∪ {x, y, z}}` containing an element `a ∈ D`, or `F₀.card = 2` leaves at
   least three sets meeting `{x, y, z}`, producing `t ∈ {x, y, z}` of frequency at least `3`.
3. Decomposition of `OMA.R_wp_frankl_conjecture_R2_H2_R1.H1` into:
   - `H1`: singleton-free union-closed families of arbitrary cardinality satisfying either Renaud's
     bounded-disjointness `3`-set condition (`#{A ∈ F | x ∉ A ∧ y ∉ A ∧ z ∉ A} ≤ 1` for some `3`-set
     `{x, y, z} ∈ F`, Renaud 1991) or Poonen's four-element `3`-set cluster condition
     (`{w, x, y}, {w, x, z}, {w, y, z} ∈ F` for pairwise distinct `w, x, y, z`, Poonen 1992).
   - `H2`: singleton-free, doublet-free union-closed families of cardinality `7 ≤ F.card` containing
     a `3`-set for which neither the Renaud bounded-disjointness condition nor the Poonen `3`-set
     cluster condition holds.
-/

namespace OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R1

/-- Adding a fixed set `S` is injective on any subfamily whose members all have the same
intersection with `S`. -/
lemma injOn_union_of_inter_eq {α : Type} (S : Set α) (G : Finset (Set α))
    (hinter : ∀ A ∈ G, ∀ B ∈ G, A ∩ S = B ∩ S) :
    Set.InjOn (fun A : Set α => A ∪ S) (G : Set (Set α)) := by
  intro A hA B hB hAB
  dsimp only at hAB
  have hAS : A ∩ S = B ∩ S := hinter A (Finset.mem_coe.mp hA) B (Finset.mem_coe.mp hB)
  ext u
  by_cases huS : u ∈ S
  · constructor
    · intro huA
      have huBS : u ∈ B ∩ S := hAS ▸ ⟨huA, huS⟩
      exact huBS.1
    · intro huB
      have huAS : u ∈ A ∩ S := hAS.symm ▸ ⟨huB, huS⟩
      exact huAS.1
  · constructor
    · intro huA
      have huBU : u ∈ B ∪ S := hAB ▸ Set.mem_union_left S huA
      rcases huBU with huB | huS'
      · exact huB
      · exact False.elim (huS huS')
    · intro huB
      have huAU : u ∈ A ∪ S := hAB.symm ▸ Set.mem_union_left S huB
      rcases huAU with huA | huS'
      · exact huA
      · exact False.elim (huS huS')

/-- Removing a fixed set `S` is injective on any subfamily whose members all have the same
intersection with `S`. -/
lemma injOn_diff_of_inter_eq {α : Type} (S : Set α) (G : Finset (Set α))
    (hinter : ∀ A ∈ G, ∀ B ∈ G, A ∩ S = B ∩ S) :
    Set.InjOn (fun A : Set α => A \ S) (G : Set (Set α)) := by
  intro A hA B hB hAB
  dsimp only at hAB
  have hAS : A ∩ S = B ∩ S := hinter A (Finset.mem_coe.mp hA) B (Finset.mem_coe.mp hB)
  ext u
  by_cases huS : u ∈ S
  · constructor
    · intro huA
      have huBS : u ∈ B ∩ S := hAS ▸ ⟨huA, huS⟩
      exact huBS.1
    · intro huB
      have huAS : u ∈ A ∩ S := hAS.symm ▸ ⟨huB, huS⟩
      exact huAS.1
  · constructor
    · intro huA
      have huBD : u ∈ B \ S := hAB ▸ ⟨huA, huS⟩
      exact huBD.1
    · intro huB
      have huAD : u ∈ A \ S := hAB.symm ▸ ⟨huB, huS⟩
      exact huAD.1

/-- In a singleton-free family `F`, if `A ∈ F` meets `{u, v, t}` strictly at `u`, then
`A ∪ {u, v, t}` cannot collapse to `{u, v, t}` itself. -/
lemma union_three_ne_self_of_no_singleton {α : Type} {F : Finset (Set α)}
    (hno1 : ¬ ∃ x : α, ({x} : Set α) ∈ F) {A : Set α} (hAF : A ∈ F)
    {u v t : α} (hu : u ∈ A) (hv : v ∉ A) (ht : t ∉ A) :
    A ∪ ({u, v, t} : Set α) ≠ ({u, v, t} : Set α) := by
  intro hEq
  apply hno1
  refine ⟨u, ?_⟩
  have hA_eq : A = ({u} : Set α) := by
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hwA
      have hwU : w ∈ ({u, v, t} : Set α) := hEq ▸ Set.mem_union_left ({u, v, t} : Set α) hwA
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwU
      rcases hwU with rfl | rfl | rfl
      · rfl
      · exact False.elim (hv hwA)
      · exact False.elim (ht hwA)
    · rintro rfl
      exact hu
  rwa [← hA_eq]

/-- Every nonempty subfamily of a finite union-closed family admits a member of the family
containing all members of the subfamily. -/
lemma exists_sup_mem_of_subset {α : Type} (G : Finset (Set α))
    (hU : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) :
    ∀ S : Finset (Set α), S ⊆ G → S.Nonempty → ∃ M ∈ G, ∀ B ∈ S, B ⊆ M := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro _ hne
    rcases hne with ⟨B, hB⟩
    simp at hB
  · intro A R _ ih hsub _
    have hAG : A ∈ G := hsub (Finset.mem_insert_self A R)
    by_cases hR : R.Nonempty
    · have hR_sub : R ⊆ G := (Finset.subset_insert A R).trans hsub
      obtain ⟨M₀, hM₀G, hM₀_sup⟩ := ih hR_sub hR
      refine ⟨A ∪ M₀, hU A hAG M₀ hM₀G, ?_⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBR
      · exact Set.subset_union_left
      · exact (hM₀_sup B hBR).trans Set.subset_union_right
    · refine ⟨A, hAG, ?_⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBR
      · exact Set.Subset.rfl
      · exact False.elim (hR ⟨B, hBR⟩)

private lemma small_three_set_frankl_le_six {α : Type} (F : Finset (Set α))
    (hlo : 5 ≤ F.card) (hhi : F.card ≤ 6)
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h3set : ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F)
    (hge2 : ∀ x y z : α, (x ≠ y ∧ y ≠ z ∧ x ≠ z) → ({x, y, z} : Set α) ∈ F →
      ¬ (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
          (fun _ => Classical.propDecidable _) F).card ≤ 1) :
    ∃ a : α,
      F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card := by
  classical
  have hfilt : ∀ a : α,
      (@Finset.filter _ (fun A : Set α => a ∈ A) (fun _ => Classical.propDecidable _) F) =
        F.filter (fun A : Set α => a ∈ A) :=
    fun _ => by congr
  obtain ⟨x, y, z, hxy, hyz, hxz, hTF⟩ := h3set
  let T : Set α := {x, y, z}
  have hxT : x ∈ T := Set.mem_insert x {y, z}
  have hyT : y ∈ T := Set.mem_insert_of_mem x (Set.mem_insert y {z})
  have hzT : z ∈ T := Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z))
  let F₀ : Finset (Set α) := F.filter (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
  have hF₀_eq :
      (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
        (fun _ => Classical.propDecidable _) F) = F₀ := by
    congr
  have hF₀_not_le1 : ¬ F₀.card ≤ 1 := by
    rw [← hF₀_eq]
    exact hge2 x y z ⟨hxy, hyz, hxz⟩ hTF
  have hF₀_ge2 : 2 ≤ F₀.card := by omega
  let F₀_pos : Finset (Set α) := F₀.filter (fun A : Set α => A.Nonempty)
  have hF₀_sub_ins : F₀ ⊆ insert (∅ : Set α) F₀_pos := by
    intro A hA
    by_cases hAne : A.Nonempty
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA, hAne⟩)
    · have hA_emp : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      rw [hA_emp]
      exact Finset.mem_insert_self ∅ F₀_pos
  have hF₀_le_pos : F₀.card ≤ F₀_pos.card + 1 :=
    (Finset.card_le_card hF₀_sub_ins).trans (Finset.card_insert_le ∅ F₀_pos)
  have hpos_ne : F₀_pos.Nonempty := Finset.card_pos.mp (by omega)
  have hpos_U : ∀ A ∈ F₀_pos, ∀ B ∈ F₀_pos, A ∪ B ∈ F₀_pos := by
    intro A hA B hB
    rcases Finset.mem_filter.mp hA with ⟨hA₀, u, huA⟩
    rcases Finset.mem_filter.mp hA₀ with ⟨hAF, hxA, hyA, hzA⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hB).1 with ⟨hBF, hxB, hyB, hzB⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hU A hAF B hBF, ?_, ?_, ?_⟩, ⟨u, Set.mem_union_left B huA⟩⟩
    · intro hxU
      rcases hxU with hx | hx
      · exact hxA hx
      · exact hxB hx
    · intro hyU
      rcases hyU with hy | hy
      · exact hyA hy
      · exact hyB hy
    · intro hzU
      rcases hzU with hz | hz
      · exact hzA hz
      · exact hzB hz
  obtain ⟨M, hM_pos, hM_sup⟩ :=
    exists_sup_mem_of_subset F₀_pos hpos_U F₀_pos (Finset.Subset.refl F₀_pos) hpos_ne
  rcases Finset.mem_filter.mp hM_pos with ⟨hM₀, m₀, hm₀M⟩
  rcases Finset.mem_filter.mp hM₀ with ⟨hMF, hxM, hyM, hzM⟩
  have hMTF : M ∪ T ∈ F := hU M hMF T hTF
  by_cases hpos2 : 2 ≤ F₀_pos.card
  · have her_card : (F₀_pos.erase M).card = F₀_pos.card - 1 := Finset.card_erase_of_mem hM_pos
    obtain ⟨D, hD_er⟩ := Finset.card_pos.mp (by omega : 0 < (F₀_pos.erase M).card)
    rcases Finset.mem_erase.mp hD_er with ⟨hDM_ne, hD_pos⟩
    rcases Finset.mem_filter.mp hD_pos with ⟨hD₀, a, haD⟩
    rcases Finset.mem_filter.mp hD₀ with ⟨hDF, hxD, _, _⟩
    have hDM_sub : D ⊆ M := hM_sup D hD_pos
    have haM : a ∈ M := hDM_sub haD
    have hDTF : D ∪ T ∈ F := hU D hDF T hTF
    have hD_ne_DT : D ≠ D ∪ T := fun h => hxD (h.symm ▸ Set.mem_union_right D hxT)
    have hD_ne_MT : D ≠ M ∪ T := fun h => hxD (h.symm ▸ Set.mem_union_right M hxT)
    have hM_ne_DT : M ≠ D ∪ T := fun h => hxM (h.symm ▸ Set.mem_union_right D hxT)
    have hM_ne_MT : M ≠ M ∪ T := fun h => hxM (h.symm ▸ Set.mem_union_right M hxT)
    have hDT_ne_MT : D ∪ T ≠ M ∪ T := by
      intro hEq
      apply hDM_ne
      ext u
      constructor
      · intro huD
        exact hDM_sub huD
      · intro huM
        have huDT : u ∈ D ∪ T := hEq.symm ▸ Set.mem_union_left T huM
        rcases huDT with huD | huT
        · exact huD
        · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at huT
          rcases huT with rfl | rfl | rfl
          · exact False.elim (hxM huM)
          · exact False.elim (hyM huM)
          · exact False.elim (hzM huM)
    have hD_notMem : D ∉ ({M, D ∪ T, M ∪ T} : Finset (Set α)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hDM_ne, hD_ne_DT, hD_ne_MT⟩
    have hM_notMem : M ∉ ({D ∪ T, M ∪ T} : Finset (Set α)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hM_ne_DT, hM_ne_MT⟩
    have hDT_notMem : D ∪ T ∉ ({M ∪ T} : Finset (Set α)) :=
      Finset.notMem_singleton.mpr hDT_ne_MT
    have hcard4 : ({D, M, D ∪ T, M ∪ T} : Finset (Set α)).card = 4 := by
      rw [Finset.card_insert_of_notMem hD_notMem,
        Finset.card_insert_of_notMem hM_notMem,
        Finset.card_insert_of_notMem hDT_notMem,
        Finset.card_singleton]
    have hsub4 : ({D, M, D ∪ T, M ∪ T} : Finset (Set α)) ⊆ F.filter (fun X : Set α => a ∈ X) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hDF, haD⟩
      · exact Finset.mem_filter.mpr ⟨hMF, haM⟩
      · exact Finset.mem_filter.mpr ⟨hDTF, Set.mem_union_left T haD⟩
      · exact Finset.mem_filter.mpr ⟨hMTF, Set.mem_union_left T haM⟩
    have hfreq4 : 4 ≤ (F.filter (fun X : Set α => a ∈ X)).card := by
      rw [← hcard4]
      exact Finset.card_le_card hsub4
    refine ⟨a, ?_⟩
    rw [hfilt a]
    omega
  · have hF₀_card2 : F₀.card = 2 := by omega
    let F_hit : Finset (Set α) := F.filter (fun A : Set α => ¬ (x ∉ A ∧ y ∉ A ∧ z ∉ A))
    have hsplit : F₀.card + F_hit.card = F.card :=
      Finset.card_filter_add_card_filter_not (s := F) (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
    have hhit_ge3 : 3 ≤ F_hit.card := by omega
    let S₂ : Finset (Set α) := {T, M ∪ T}
    have hS₂_le2 : S₂.card ≤ 2 := Finset.card_le_two
    have hnot_sub : ¬ F_hit ⊆ S₂ := fun hsub => by
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨E, hE_hit, hE_not_S₂⟩ := Finset.not_subset.mp hnot_sub
    rcases Finset.mem_filter.mp hE_hit with ⟨hEF, hE_meet⟩
    have hTM_ne : T ≠ M ∪ T := by
      intro hEq
      have hmT : m₀ ∈ T := hEq.symm ▸ Set.mem_union_left T hm₀M
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hmT
      rcases hmT with rfl | rfl | rfl
      · exact hxM hm₀M
      · exact hyM hm₀M
      · exact hzM hm₀M
    have hT_ne_E : T ≠ E := fun h =>
      hE_not_S₂ (by rw [← h]; exact Finset.mem_insert_self T {M ∪ T})
    have hMT_ne_E : M ∪ T ≠ E := fun h =>
      hE_not_S₂ (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (M ∪ T)))
    have h3_of_mem : ∀ t : α, t ∈ T → t ∈ E →
        F.card ≤ 2 * (F.filter (fun X : Set α => t ∈ X)).card := by
      intro t htT htE
      have hT_notMem : T ∉ ({M ∪ T, E} : Finset (Set α)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hTM_ne, hT_ne_E⟩
      have hMT_notMem : M ∪ T ∉ ({E} : Finset (Set α)) :=
        Finset.notMem_singleton.mpr hMT_ne_E
      have hcard3 : ({T, M ∪ T, E} : Finset (Set α)).card = 3 := by
        rw [Finset.card_insert_of_notMem hT_notMem,
          Finset.card_insert_of_notMem hMT_notMem,
          Finset.card_singleton]
      have hsub3 : ({T, M ∪ T, E} : Finset (Set α)) ⊆ F.filter (fun X : Set α => t ∈ X) := by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hTF, htT⟩
        · exact Finset.mem_filter.mpr ⟨hMTF, Set.mem_union_right M htT⟩
        · exact Finset.mem_filter.mpr ⟨hEF, htE⟩
      have hfreq3 : 3 ≤ (F.filter (fun X : Set α => t ∈ X)).card := by
        rw [← hcard3]
        exact Finset.card_le_card hsub3
      omega
    by_cases hxE : x ∈ E
    · refine ⟨x, ?_⟩
      rw [hfilt x]
      exact h3_of_mem x hxT hxE
    · by_cases hyE : y ∈ E
      · refine ⟨y, ?_⟩
        rw [hfilt y]
        exact h3_of_mem y hyT hyE
      · by_cases hzE : z ∈ E
        · refine ⟨z, ?_⟩
          rw [hfilt z]
          exact h3_of_mem z hzT hzE
        · exact False.elim (hE_meet ⟨hxE, hyE, hzE⟩)

/-- Frankl's conjecture for singleton-free union-closed families of arbitrary cardinality satisfying
either Renaud's bounded-disjointness `3`-set condition (at most one member disjoint from some
`3`-set `{x, y, z} ∈ F`) or Poonen's four-element `3`-set cluster condition
(`{w, x, y}, {w, x, z}, {w, y, z} ∈ F` for pairwise distinct `w, x, y, z`). -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ ∃ x : α, ({x} : Set α) ∈ F) →
    ((∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F ∧
        (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
          (fun _ => Classical.propDecidable _) F).card ≤ 1) ∨
     (∃ w x y z : α, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ({w, x, y} : Set α) ∈ F ∧ ({w, x, z} : Set α) ∈ F ∧ ({w, y, z} : Set α) ∈ F)) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

/-- Frankl's conjecture for singleton-free, doublet-free union-closed families of size `7 ≤ F.card`
containing a `3`-element set in which every `3`-element set has at least two disjoint family members
and no four pairwise distinct elements form a three-edge `3`-set star `{w, x, y}, {w, x, z}, {w, y, z}`. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    7 ≤ F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (¬ ∃ x : α, ({x} : Set α) ∈ F) →
    (¬ ∃ x y : α, x ≠ y ∧ ({x, y} : Set α) ∈ F) →
    (∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F) →
    ¬ ((∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F ∧
          (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
            (fun _ => Classical.propDecidable _) F).card ≤ 1) ∨
       (∃ w x y z : α, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          ({w, x, y} : Set α) ∈ F ∧ ({w, x, z} : Set α) ∈ F ∧ ({w, y, z} : Set α) ∈ F)) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 α F hcard5 hU hne hno1 hno2 h3set
  by_cases hreg :
      (∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F ∧
        (@Finset.filter _ (fun A : Set α => x ∉ A ∧ y ∉ A ∧ z ∉ A)
          (fun _ => Classical.propDecidable _) F).card ≤ 1) ∨
      (∃ w x y z : α, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ({w, x, y} : Set α) ∈ F ∧ ({w, x, z} : Set α) ∈ F ∧ ({w, y, z} : Set α) ∈ F)
  · exact h1 α F hU hno1 hreg
  · by_cases hcard6 : F.card ≤ 6
    · refine small_three_set_frankl_le_six F hcard5 hcard6 hU h3set ?_
      intro x y z ⟨hxy, hyz, hxz⟩ hTF hle1
      exact hreg (Or.inl ⟨x, y, z, hxy, hyz, hxz, hTF, hle1⟩)
    · exact h2 α F (by omega) hU hne hno1 hno2 h3set hreg

end OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R1
