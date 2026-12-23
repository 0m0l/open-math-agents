-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-! Reduction of Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2.R2.H1.R1.H2:
splits the n = 7 templates into H1 (mask 8757838336) and the three independence-number
branches H2 (α = 4), H3 (α = 5), H4 (α = 6) for mask 33688088, discharging α ≥ 7 directly
and establishing α ≥ 4 via R(3, 4) = 9 ≤ 13. -/


/-! Glue lemmas combining the independence-number branches for `n = 6, 7`. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1
open SimpleGraph Finset

lemma not_adj_of_cliqueFree_three {V : Type*} [DecidableEq V] {C : SimpleGraph V}
    (ht : C.CliqueFree 3) {u v w : V} (huv : C.Adj u v) (huw : C.Adj u w) : ¬ C.Adj v w := by
  intro hvw
  exact ht {u, v, w} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)

lemma neighbor_indep {V : Type*} [Fintype V] [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (v : V) :
    ∀ x ∈ C.neighborFinset v, ∀ y ∈ C.neighborFinset v, ¬ C.Adj x y := by
  intro x hx y hy
  exact not_adj_of_cliqueFree_three ht ((C.mem_neighborFinset v x).mp hx)
    ((C.mem_neighborFinset v y).mp hy)


lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (S : Finset V) (hS : 6 ≤ S.card) :
    ∃ J ⊆ S, J.card = 3 ∧ ∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y := by
  by_cases hhi : ∃ v ∈ S, 3 ≤ (S.filter (C.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := hhi
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdv
    refine ⟨J, hJsub.trans (Finset.filter_subset _ _), hJcard, ?_⟩
    intro x hx y hy
    exact not_adj_of_cliqueFree_three ht
      (Finset.mem_filter.mp (hJsub hx)).2 (Finset.mem_filter.mp (hJsub hy)).2
  · push Not at hhi
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let N := S.filter (C.Adj x)
    let R := (S.erase x) \ N
    have hNx : x ∉ N := by simp [N]
    have hN_le : N.card ≤ 2 := Nat.le_of_lt_succ (hhi x hx)
    have hR_card : 3 ≤ R.card := by
      have hsub : N ⊆ S.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      have h1 : R.card = (S.erase x).card - N.card := Finset.card_sdiff_of_subset hsub
      have h2 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      omega
    obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hR_card
    have hx_not_adj_T : ∀ y ∈ T, ¬ C.Adj x y := by
      intro y hy
      have hyR := hTR hy
      intro hadj
      exact (Finset.mem_sdiff.mp hyR).2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hyR).1, hadj⟩)
    have hx_not_T : x ∉ T := fun hxT => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTR hxT)).1).1 rfl
    by_cases hind : ∀ a ∈ T, ∀ b ∈ T, ¬ C.Adj a b
    · exact ⟨T, hTR.trans (Finset.sdiff_subset.trans (Finset.erase_subset _ _)), hTcard, hind⟩
    · push Not at hind
      obtain ⟨a, ha, b, hb, hab⟩ := hind
      have hne_ab : a ≠ b := hab.ne
      have hrest : 1 ≤ ((T.erase a).erase b).card := by
        have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_ab.symm, hb⟩
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcT : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc).2
      have hno_both : ¬ C.Adj c a ∨ ¬ C.Adj c b := by
        by_contra! h
        exact not_adj_of_cliqueFree_three ht hab h.1.symm h.2.symm
      rcases hno_both with hna | hnb
      · refine ⟨{x, a, c}, ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR ha)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hcT)).1
        · have hxa : x ≠ a := fun h => hx_not_T (h ▸ ha)
          have hxc : x ≠ c := fun h => hx_not_T (h ▸ hcT)
          simp [Finset.card_insert_of_notMem, hxa, hxc, hca.symm]
        · intro p hp q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq]
          · exact C.loopless.irrefl _
          · exact hx_not_adj_T a ha
          · exact hx_not_adj_T c hcT
          · exact fun h => hx_not_adj_T a ha h.symm
          · exact C.loopless.irrefl _
          · exact fun h => hna h.symm
          · exact fun h => hx_not_adj_T c hcT h.symm
          · exact hna
          · exact C.loopless.irrefl _
      · refine ⟨{x, b, c}, ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hb)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hcT)).1
        · have hxb : x ≠ b := fun h => hx_not_T (h ▸ hb)
          have hxc : x ≠ c := fun h => hx_not_T (h ▸ hcT)
          simp [Finset.card_insert_of_notMem, hxb, hxc, hcb.symm]
        · intro p hp q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq]
          · exact C.loopless.irrefl _
          · exact hx_not_adj_T b hb
          · exact hx_not_adj_T c hcT
          · exact fun h => hx_not_adj_T b hb h.symm
          · exact C.loopless.irrefl _
          · exact fun h => hnb h.symm
          · exact fun h => hx_not_adj_T c hcT h.symm
          · exact hnb
          · exact C.loopless.irrefl _

/-- If `I` is an independent set of size 3 in `C` and `w ∉ I` has at most 1 neighbor in `I`,
then `K_4 - e` (mask `2048`) embeds in `Cᶜ`. -/

private def Emb (N n mask : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ e : Fin n ↪ Fin N, ∀ i j, i ≠ j → mask.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)

private def Ind (N k : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ l : Fin k ↪ Fin N, ∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)

theorem emb_of_finset {N n mask : Nat} (C : SimpleGraph (Fin N)) (I : Finset (Fin N)) (hcard : n ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) : Emb N n mask C := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hcard
  have heq : Fintype.card (Fin n) = Fintype.card J := by simp [hJcard]
  let iso : Fin n ≃ J := Fintype.equivOfCardEq heq
  refine ⟨iso.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _
  exact hind _ (hJI (iso i).property) _ (hJI (iso j).property)

theorem ind_of_finset {N k : Nat} (C : SimpleGraph (Fin N)) (I : Finset (Fin N)) (hcard : k ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) : Ind N k C := by
  obtain ⟨e, he⟩ := emb_of_finset (mask := 0) C I hcard hind
  exact ⟨e, fun i j hij => he i j hij (by simp)⟩

theorem finset_of_ind {N k : Nat} {C : SimpleGraph (Fin N)} (h : Ind N k C) :
    ∃ I : Finset (Fin N), I.card = k ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
  obtain ⟨l, hl⟩ := h
  refine ⟨Finset.univ.image l, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ l.injective]; simp
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    by_cases hij : i = j
    · subst hij; exact C.loopless.irrefl _
    · exact hl i j hij

theorem emb_of_ind {N n mask : Nat} {C : SimpleGraph (Fin N)} (h : Ind N n C) : Emb N n mask C := by
  obtain ⟨I, hcard, hind⟩ := finset_of_ind h
  exact emb_of_finset C I hcard.ge hind

/-- Triangle-free graphs on 13 vertices have an independent set of size 4 (`R(3,4) = 9`). -/
theorem exists_indep_four (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3) : Ind 13 4 C := by
  classical
  by_cases hd : ∃ v, 4 ≤ C.degree v
  · obtain ⟨v, hv⟩ := hd
    apply ind_of_finset C (C.neighborFinset v) (by simpa using hv)
    exact neighbor_indep ht v
  · push Not at hd
    let v : Fin 13 := 0
    let S := Finset.univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hScard : 9 ≤ S.card := by
      have hcard_ins : (insert v (C.neighborFinset v)).card = C.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : S.card = (Finset.univ : Finset (Fin 13)).card - (insert v (C.neighborFinset v)).card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin, hcard_ins] at hsub
      have := hd v
      omega
    obtain ⟨J, hJS, hJcard, hJind⟩ := exists_indep_three C ht S (by omega)
    have hvS : ∀ x ∈ S, x ≠ v ∧ ¬ C.Adj v x := by
      intro x hx
      have := (Finset.mem_sdiff.mp hx).2
      simp only [Finset.mem_insert, C.mem_neighborFinset, not_or] at this
      exact this
    have hvJ : v ∉ J := fun h => (hvS v (hJS h)).1 rfl
    apply ind_of_finset C (insert v J)
    · rw [Finset.card_insert_of_notMem hvJ, hJcard]
    · intro x hx y hy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact C.loopless.irrefl _
      · exact (hvS y (hJS hy)).2
      · exact fun a => (hvS x (hJS hx)).2 a.symm
      · exact hJind x hx y hy




private theorem n7_combine {mask : Nat} (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3)
    (c4 : ∀ l : Fin 4 ↪ Fin 13, (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
      ¬ (∃ g : Fin 5 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) → Emb 13 7 mask C)
    (c5 : ∀ l : Fin 5 ↪ Fin 13, (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
      ¬ (∃ g : Fin 6 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) → Emb 13 7 mask C)
    (c6 : ∀ l : Fin 6 ↪ Fin 13, (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
      ¬ (∃ g : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) → Emb 13 7 mask C) :
    Emb 13 7 mask C := by
  by_cases h7 : Ind 13 7 C
  · exact emb_of_ind h7
  · by_cases h6 : Ind 13 6 C
    · obtain ⟨l, hl⟩ := h6
      exact c6 l hl h7
    · by_cases h5 : Ind 13 5 C
      · obtain ⟨l, hl⟩ := h5
        exact c5 l hl h6
      · obtain ⟨l, hl⟩ := exists_indep_four C ht
        exact c4 l hl h5

/-- n = 7 template 8757838336. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
    ∃ e : Fin 7 ↪ Fin 13,
      ∀ i j, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- n = 7 template 33688088, α = 4. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 13)), C.CliqueFree 3 →
    ∀ (l : Fin 4 ↪ Fin 13), (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
    ¬ (∃ g : Fin 5 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) →
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- n = 7 template 33688088, α = 5. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 13)), C.CliqueFree 3 →
    ∀ (l : Fin 5 ↪ Fin 13), (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
    ¬ (∃ g : Fin 6 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) →
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- n = 7 template 33688088, α = 6. -/
def H4 : Prop :=
  ∀ (C : SimpleGraph (Fin 13)), C.CliqueFree 3 →
    ∀ (l : Fin 6 ↪ Fin 13), (∀ i j, i ≠ j → ¬ C.Adj (l i) (l j)) →
    ¬ (∃ g : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j → ¬ C.Adj (g i) (g j)) →
    ∃ e : Fin 7 ↪ Fin 13, ∀ i j, i ≠ j →
      (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 m hm C ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h1 C ht
  · exact n7_combine C ht (h2 C ht) (h3 C ht) (h4 C ht)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1
