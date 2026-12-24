-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1

/-! Partial proof and split of `Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2`:
proves the general triangle-free embedding helpers (`embed_of_indep`, `embed_of_max_deg`,
`r33_of_card_ge`) and fully discharges the `n = 4` (mask `2048`) and `n = 5` (mask `540672`)
template cases from scratch, splitting the remaining templates into `H1` (`n = 6..9`) and
`H2` (`n = 10..12`). -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2

open SimpleGraph Finset

private lemma not_adj_of_cliqueFree_three {V : Type*} [DecidableEq V] {C : SimpleGraph V}
    (ht : C.CliqueFree 3) {u v w : V} (huv : C.Adj u v) (huw : C.Adj u w) : ¬ C.Adj v w := by
  intro hvw
  exact ht {u, v, w} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)

private lemma neighbor_indep {V : Type*} [Fintype V] [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (v : V) :
    ∀ x ∈ C.neighborFinset v, ∀ y ∈ C.neighborFinset v, ¬ C.Adj x y := by
  intro x hx y hy
  exact not_adj_of_cliqueFree_three ht ((C.mem_neighborFinset v x).mp hx)
    ((C.mem_neighborFinset v y).mp hy)

private lemma embed_of_indep {n m : ℕ} (mask : ℕ) (C : SimpleGraph (Fin m))
    (I : Finset (Fin m)) (hcard : n ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :
    ∃ e : Fin n ↪ Fin m,
      ∀ i j, i ≠ j → mask.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hcard
  have heq : Fintype.card (Fin n) = Fintype.card J := by simp [hJcard]
  let iso : Fin n ≃ J := Fintype.equivOfCardEq heq
  refine ⟨iso.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _
  exact hind _ (hJI (iso i).property) _ (hJI (iso j).property)

private lemma embed_of_max_deg {n m : ℕ} (mask : ℕ) (C : SimpleGraph (Fin m)) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (v : Fin m) (hdeg : n ≤ C.degree v) :
    ∃ e : Fin n ↪ Fin m,
      ∀ i j, i ≠ j → mask.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  apply embed_of_indep mask C (C.neighborFinset v)
  · simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  · exact neighbor_indep ht v

/-- Every triangle-free graph on a set of at least 6 vertices contains an independent set of size 3. -/
private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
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
private lemma embed_n4_of_indep_and_ext {C : SimpleGraph (Fin 7)} [DecidableRel C.Adj]
    (I : Finset (Fin 7)) (hI : I.card = 3) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (w : Fin 7) (hw : w ∉ I) (hdeg : (I.filter (C.Adj w)).card ≤ 1) :
    ∃ e : Fin 4 ↪ Fin 7,
      ∀ i j, i ≠ j → (2048 : ℕ).testBit ((min i j).val * 4 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  have hnon_card : 2 ≤ (I.filter (fun x => ¬ C.Adj w x)).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := I) (p := fun x => C.Adj w x)
    have hsum' : (I.filter (C.Adj w)).card + (I.filter (fun x => ¬ C.Adj w x)).card = I.card := hsum
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hnon_card
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
  have haI : a ∈ I := (Finset.mem_filter.mp (hPsub (by simp))).1
  have hbI : b ∈ I := (Finset.mem_filter.mp (hPsub (by simp))).1
  have hwa : ¬ C.Adj w a := (Finset.mem_filter.mp (hPsub (by simp))).2
  have hwb : ¬ C.Adj w b := (Finset.mem_filter.mp (hPsub (by simp))).2
  have hrem_card : 1 ≤ ((I.erase a).erase b).card := by
    have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbI⟩
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haI]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem_card
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc).2
  have hwa' : a ≠ w := fun h => hw (h ▸ haI)
  have hwb' : b ≠ w := fun h => hw (h ▸ hbI)
  have hwc' : c ≠ w := fun h => hw (h ▸ hcI)
  let f : Fin 4 → Fin 7 := ![a, b, c, w]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd hij hab
    · exact absurd hij hca.symm
    · exact absurd hij hwa'
    · exact absurd hij hab.symm
    · exact absurd hij hcb.symm
    · exact absurd hij hwb'
    · exact absurd hij hca
    · exact absurd hij hcb
    · exact absurd hij hwc'
    · exact absurd hij hwa'.symm
    · exact absurd hij hwb'.symm
    · exact absurd hij hwc'.symm
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro i j hij hbit
  fin_cases i <;> fin_cases j <;> dsimp [f] at hbit ⊢
  all_goals first
    | exact absurd rfl hij
    | exact hind _ (by assumption) _ (by assumption)
    | (exfalso; revert hbit; decide)
    | exact fun h => hwa h.symm
    | exact hwa
    | exact fun h => hwb h.symm
    | exact hwb

/-- Full proof of the `n = 4` case (mask `2048`). -/
private lemma case_n4 (C : SimpleGraph (Fin 7)) (ht : C.CliqueFree 3) :
    ∃ e : Fin 4 ↪ Fin 7,
      ∀ i j, i ≠ j → (2048 : ℕ).testBit ((min i j).val * 4 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  classical
  by_cases h4 : ∃ v : Fin 7, 4 ≤ C.degree v
  · obtain ⟨v, hv⟩ := h4
    exact embed_of_max_deg 2048 C ht v hv
  push Not at h4
  by_cases h3 : ∃ v : Fin 7, C.degree v = 3
  · obtain ⟨v, hv⟩ := h3
    let I := C.neighborFinset v
    have hI : I.card = 3 := by simpa [I, SimpleGraph.card_neighborFinset_eq_degree] using hv
    have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := neighbor_indep ht v
    let R := Finset.univ \ insert v I
    have hvI : v ∉ I := by simp [I]
    have hRcard : R.card = 3 := by
      have hcard_ins : (insert v I).card = 4 := by rw [Finset.card_insert_of_notMem hvI, hI]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard_ins]
    by_cases hext : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 1
    · obtain ⟨w, hwR, hdw⟩ := hext
      have hwI : w ∉ I := fun h => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem h)
      exact embed_n4_of_indep_and_ext I hI hind w hwI hdw
    · push Not at hext
      have hRind : ∀ x ∈ R, ∀ y ∈ R, ¬ C.Adj x y := by
        intro x hx y hy hxy
        have hdx : 2 ≤ (I.filter (C.Adj x)).card := hext x hx
        have hdy : 2 ≤ (I.filter (C.Adj y)).card := hext y hy
        have hnot_disj : ¬ Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)) := by
          intro hdisj
          have hcard_u := Finset.card_union_of_disjoint hdisj
          have hle : (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≤ I.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          omega
        obtain ⟨u, hux, huy⟩ := Finset.not_disjoint_iff.mp hnot_disj
        exact not_adj_of_cliqueFree_three ht hxy (Finset.mem_filter.mp hux).2 (Finset.mem_filter.mp huy).2
      have hvR : v ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v I)
      apply embed_of_indep 2048 C (insert v R)
      · rw [Finset.card_insert_of_notMem hvR, hRcard]
      · intro x hx y hy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact C.loopless.irrefl _
        · intro h
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h))
        · intro h
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h.symm))
        · exact hRind x hx y hy
  · have hle2 : ∀ v : Fin 7, C.degree v ≤ 2 := fun v => by
      have h1 := h4 v
      have h2 : C.degree v ≠ 3 := fun heq => h3 ⟨v, heq⟩
      omega
    obtain ⟨I, _, hIcard, hind⟩ := exists_indep_three C ht Finset.univ (by simp)
    let R := Finset.univ \ I
    have hRcard : R.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hIcard]
    have hsum_le : ∑ w ∈ R, (I.filter (C.Adj w)).card ≤ 6 := by
      have hswap : ∑ w ∈ R, (I.filter (C.Adj w)).card = ∑ u ∈ I, (R.filter (C.Adj u)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        simp [SimpleGraph.adj_comm]
      rw [hswap]
      calc ∑ u ∈ I, (R.filter (C.Adj u)).card
          ≤ ∑ u ∈ I, C.degree u := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw => ?_
            exact (C.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2
        _ ≤ ∑ _u ∈ I, 2 := Finset.sum_le_sum fun u _ => hle2 u
        _ = 6 := by simp [hIcard]
    have hext : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 1 := by
      by_contra! hall
      have hge : 8 ≤ ∑ w ∈ R, (I.filter (C.Adj w)).card := by
        calc 8 = ∑ _w ∈ R, 2 := by simp [hRcard]
          _ ≤ ∑ w ∈ R, (I.filter (C.Adj w)).card := Finset.sum_le_sum fun w hw => hall w hw
      omega
    obtain ⟨w, hwR, hdw⟩ := hext
    exact embed_n4_of_indep_and_ext I hIcard hind w (Finset.mem_sdiff.mp hwR).2 hdw

/-- If `I` is an independent set of size 4 in `C` and `w ∉ I` has at most 2 neighbors in `I`,
then `K_5 - P_3` (mask `540672`) embeds in `Cᶜ`. -/
private lemma embed_n5_of_indep_and_ext {C : SimpleGraph (Fin 9)} [DecidableRel C.Adj]
    (I : Finset (Fin 9)) (hI : I.card = 4) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (w : Fin 9) (hw : w ∉ I) (hdeg : (I.filter (C.Adj w)).card ≤ 2) :
    ∃ e : Fin 5 ↪ Fin 9,
      ∀ i j, i ≠ j → (540672 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  have hnon_card : 2 ≤ (I.filter (fun x => ¬ C.Adj w x)).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := I) (p := fun x => C.Adj w x)
    have hsum' : (I.filter (C.Adj w)).card + (I.filter (fun x => ¬ C.Adj w x)).card = I.card := hsum
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hnon_card
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
  have haI : a ∈ I := (Finset.mem_filter.mp (hPsub (by simp))).1
  have hbI : b ∈ I := (Finset.mem_filter.mp (hPsub (by simp))).1
  have hwa : ¬ C.Adj w a := (Finset.mem_filter.mp (hPsub (by simp))).2
  have hwb : ¬ C.Adj w b := (Finset.mem_filter.mp (hPsub (by simp))).2
  have hrem_card : ((I.erase a).erase b).card = 2 := by
    have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbI⟩
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haI]
    omega
  obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hc_mem : c ∈ (I.erase a).erase b := hcd_eq ▸ by simp
  have hd_mem : d ∈ (I.erase a).erase b := hcd_eq ▸ by simp
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc_mem).2
  have hdb : d ≠ b := (Finset.mem_erase.mp hd_mem).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
  have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hd_mem).2
  have hwa' : a ≠ w := fun h => hw (h ▸ haI)
  have hwb' : b ≠ w := fun h => hw (h ▸ hbI)
  have hwc' : c ≠ w := fun h => hw (h ▸ hcI)
  have hwd' : d ≠ w := fun h => hw (h ▸ hdI)
  let f : Fin 5 → Fin 9 := ![a, b, c, d, w]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij hab | exact absurd hij hab.symm
      | exact absurd hij hca | exact absurd hij hca.symm
      | exact absurd hij hcb | exact absurd hij hcb.symm
      | exact absurd hij hda | exact absurd hij hda.symm
      | exact absurd hij hdb | exact absurd hij hdb.symm
      | exact absurd hij hcd | exact absurd hij hcd.symm
      | exact absurd hij hwa' | exact absurd hij hwa'.symm
      | exact absurd hij hwb' | exact absurd hij hwb'.symm
      | exact absurd hij hwc' | exact absurd hij hwc'.symm
      | exact absurd hij hwd' | exact absurd hij hwd'.symm
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro i j hij hbit
  fin_cases i <;> fin_cases j <;> dsimp [f] at hbit ⊢
  all_goals first
    | exact absurd rfl hij
    | exact hind _ (by assumption) _ (by assumption)
    | (exfalso; revert hbit; decide)
    | exact fun h => hwa h.symm
    | exact hwa
    | exact fun h => hwb h.symm
    | exact hwb

/-- Full proof of the `n = 5` case (mask `540672`). -/
private lemma case_n5 (C : SimpleGraph (Fin 9)) (ht : C.CliqueFree 3) :
    ∃ e : Fin 5 ↪ Fin 9,
      ∀ i j, i ≠ j → (540672 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  classical
  by_cases h5 : ∃ v : Fin 9, 5 ≤ C.degree v
  · obtain ⟨v, hv⟩ := h5
    exact embed_of_max_deg 540672 C ht v hv
  push Not at h5
  by_cases h4 : ∃ v : Fin 9, C.degree v = 4
  · obtain ⟨v, hv⟩ := h4
    let I := C.neighborFinset v
    have hI : I.card = 4 := by simpa [I, SimpleGraph.card_neighborFinset_eq_degree] using hv
    have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := neighbor_indep ht v
    let R := Finset.univ \ insert v I
    have hvI : v ∉ I := by simp [I]
    have hRcard : R.card = 4 := by
      have hcard_ins : (insert v I).card = 5 := by rw [Finset.card_insert_of_notMem hvI, hI]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard_ins]
    by_cases hext : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 2
    · obtain ⟨w, hwR, hdw⟩ := hext
      have hwI : w ∉ I := fun h => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem h)
      exact embed_n5_of_indep_and_ext I hI hind w hwI hdw
    · push Not at hext
      have hRind : ∀ x ∈ R, ∀ y ∈ R, ¬ C.Adj x y := by
        intro x hx y hy hxy
        have hdx : 3 ≤ (I.filter (C.Adj x)).card := hext x hx
        have hdy : 3 ≤ (I.filter (C.Adj y)).card := hext y hy
        have hnot_disj : ¬ Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)) := by
          intro hdisj
          have hcard_u := Finset.card_union_of_disjoint hdisj
          have hle : (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≤ I.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          omega
        obtain ⟨u, hux, huy⟩ := Finset.not_disjoint_iff.mp hnot_disj
        exact not_adj_of_cliqueFree_three ht hxy (Finset.mem_filter.mp hux).2 (Finset.mem_filter.mp huy).2
      have hvR : v ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v I)
      apply embed_of_indep 540672 C (insert v R)
      · rw [Finset.card_insert_of_notMem hvR, hRcard]
      · intro x hx y hy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact C.loopless.irrefl _
        · intro h
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h))
        · intro h
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h.symm))
        · exact hRind x hx y hy
  · have hle3 : ∀ v : Fin 9, C.degree v ≤ 3 := fun v => by
      have h1 := h5 v
      have h2 : C.degree v ≠ 4 := fun heq => h4 ⟨v, heq⟩
      omega
    have hlow : ∃ v : Fin 9, C.degree v ≤ 2 := by
      by_contra! hall
      have hreg : ∀ v : Fin 9, C.degree v = 3 := fun v => le_antisymm (hle3 v) (hall v)
      have heven : Even (∑ v : Fin 9, C.degree v) := by
        rw [C.sum_degrees_eq_twice_card_edges]
        exact even_two_mul _
      have hsum : ∑ v : Fin 9, C.degree v = 27 := by
        simp [hreg]
      rw [hsum] at heven
      norm_num at heven
    obtain ⟨v, hv⟩ := hlow
    let S := Finset.univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hScard : 6 ≤ S.card := by
      have hcard_ins : (insert v (C.neighborFinset v)).card = C.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : S.card = (Finset.univ : Finset (Fin 9)).card - (insert v (C.neighborFinset v)).card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin, hcard_ins] at hsub
      omega
    obtain ⟨J, hJS, hJcard, hJind⟩ := exists_indep_three C ht S hScard
    have hvJ : v ∉ J := fun h => (Finset.mem_sdiff.mp (hJS h)).2 (Finset.mem_insert_self _ _)
    let I := insert v J
    have hIcard : I.card = 4 := by rw [Finset.card_insert_of_notMem hvJ, hJcard]
    have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
      intro x hx y hy
      simp only [I, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact C.loopless.irrefl _
      · intro h
        exact (Finset.mem_sdiff.mp (hJS hy)).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h))
      · intro h
        exact (Finset.mem_sdiff.mp (hJS hx)).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h.symm))
      · exact hJind x hx y hy
    let R := Finset.univ \ I
    have hRcard : R.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hIcard]
    have hsum_le : ∑ w ∈ R, (I.filter (C.Adj w)).card ≤ 12 := by
      have hswap : ∑ w ∈ R, (I.filter (C.Adj w)).card = ∑ u ∈ I, (R.filter (C.Adj u)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        simp [SimpleGraph.adj_comm]
      rw [hswap]
      calc ∑ u ∈ I, (R.filter (C.Adj u)).card
          ≤ ∑ u ∈ I, C.degree u := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw => ?_
            exact (C.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2
        _ ≤ ∑ _u ∈ I, 3 := Finset.sum_le_sum fun u _ => hle3 u
        _ = 12 := by simp [hIcard]
    have hext : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ 2 := by
      by_contra! hall
      have hge : 15 ≤ ∑ w ∈ R, (I.filter (C.Adj w)).card := by
        calc 15 = ∑ _w ∈ R, 3 := by simp [hRcard]
          _ ≤ ∑ w ∈ R, (I.filter (C.Adj w)).card := Finset.sum_le_sum fun w hw => hall w hw
      omega
    obtain ⟨w, hwR, hdw⟩ := hext
    exact embed_n5_of_indep_and_ext I hIcard hind w (Finset.mem_sdiff.mp hwR).2 hdw

/-- Remaining dense templates for `n = 6, 7, 8, 9` (`k = 0..3`, i.e. original `k = 2..5`). -/
def H1 : Prop := ∀ k : Fin 4,
  let n := k.val + 6
  let masks := (![[541065248],
    [8757838336, 33688088],
    [36169948434793600, 70781333153792],
    [2251801971660822]] : Fin 4 → List ℕ) k
  ∀ m ∈ masks, ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
    ∃ e : Fin n ↪ Fin (2 * n - 1),
      ∀ i j, i ≠ j → m.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- Remaining dense templates for `n = 10, 11, 12` (`k = 0..2`, i.e. original `k = 6..8`). -/
def H2 : Prop := ∀ k : Fin 3,
  let n := k.val + 10
  let masks := (![[618970019714747783169716278, 72057645653176374],
    [158495020111019088292975255562, 9444734656926049394710],
    [14855280693082744087392632874, 4951760378943817067685560330,
      604831853708092460023990, 40564825856395375891792278241302]] : Fin 3 → List ℕ) k
  ∀ m ∈ masks, ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
    ∃ e : Fin n ↪ Fin (2 * n - 1),
      ∀ i j, i ≠ j → m.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1.H2 := by
  intro h1 h2 k
  dsimp only
  intro m hm C ht
  fin_cases k
  · have hm' : m = 2048 := by simpa using hm
    subst hm'
    exact case_n4 C ht
  · have hm' : m = 540672 := by simpa using hm
    subst hm'
    exact case_n5 C ht
  · exact h1 0 m hm C ht
  · exact h1 1 m hm C ht
  · exact h1 2 m hm C ht
  · exact h1 3 m hm C ht
  · exact h2 0 m hm C ht
  · exact h2 1 m hm C ht
  · exact h2 2 m hm C ht

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2
