import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

namespace E19TwoPentads

open Finset
open scoped Classical

abbrev Point := Fin 12
abbrev Block := Finset Point
abbrev Space := Finset Block

private def large (L : Space) := L.filter (fun b => 3 ≤ b.card)
private def pairs (L : Space) := L.filter (fun b => b.card = 2)
private def inc (L : Space) (v : Point) := L.filter (fun b => v ∈ b)
private def near (L : Space) (v : Point) := univ.filter (fun w => w ≠ v ∧ {v, w} ∈ pairs L)
private def weight (b : Block) := b.card - 1
private def excess (b : Block) := b.card.choose 2 - 1
private def wt (L : Space) (v : Point) := ∑ b ∈ inc (large L) v, weight b

private lemma pair_sub {α : Type*} [DecidableEq α] {x y : α} {b : Finset α} (hx : x ∈ b) (hy : y ∈ b) :
    ({x,y} : Finset α) ⊆ b := by
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma near_card (L : Space) (v : Point) :
    (near L v).card = (inc (pairs L) v).card := by
  refine card_bij (fun w _ => {v,w}) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2.2, by simp⟩
  · intro w hw z hz heq
    have hwz : w ∈ ({v,z} : Block) := heq ▸ (by simp : w ∈ ({v,w} : Block))
    exact (by simpa [(mem_filter.mp hw).2.1] using hwz)
  · intro e he
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp he).1).2
    have hv := (mem_filter.mp he).2
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, mem_filter.mpr ⟨mem_univ _, hab.symm, (mem_filter.mp he).1⟩, rfl⟩
    · refine ⟨a, mem_filter.mpr ⟨mem_univ _, hab, ?_⟩, pair_comm _ _⟩
      rw [pair_comm]; exact (mem_filter.mp he).1

private lemma sum_inc (K : Space) (O : Block) :
    (∑ v ∈ O, ∑ b ∈ inc K v, weight b) = ∑ b ∈ K, (b ∩ O).card * weight b := by
  simp only [inc, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul]
  congr 1
  congr 1
  ext v
  simp [and_comm]

private lemma star (C : Finset (Fin 5)) (P : Fin 5 → Block) (k : ℕ)
    (hC : k ≤ C.card) (hP : ∀ i ∈ C, k ≤ (P i).card) :
    ∃ I : Finset (Fin 5), I ⊆ C ∧ I.card = k ∧
      ∃ f : I → Point, Function.Injective f ∧ ∀ i : I, f i ∈ P i := by
  obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hC
  refine ⟨I, hI, hc, ?_⟩
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : I => P i)).mp
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have hsle := card_le_card (subset_univ s)
    rw [card_univ, Fintype.card_coe, hc] at hsle
    exact hsle.trans ((hP i (hI i.property)).trans
      (card_le_card (subset_biUnion_of_mem (fun j : I => P j) hi)))
  · simp [not_nonempty_iff_eq_empty.mp hs]

/- A five-coloring of the large blocks extends in the two size-five block case.
The two stars leave at most one tight point outside the size-five blocks.
A maximal matching removes all residual edges between the tight points inside
those blocks, so the tight set is a forest. -/
set_option maxHeartbeats 3000000 in
theorem solve (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 2)
    (hL35 : L.card ≤ 35)
    (hw : ((large L).biUnion id).card = 12)
    (c : ↑(large L) → Fin 5)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨A,B,hAB,hfive⟩ := card_eq_two.mp hn5
  have hAf : A ∈ L.filter (fun b => b.card = 5) := by rw [hfive]; simp
  have hBf : B ∈ L.filter (fun b => b.card = 5) := by rw [hfive]; simp
  obtain ⟨hAL,hAc⟩ := mem_filter.mp hAf
  obtain ⟨hBL,hBc⟩ := mem_filter.mp hBf
  have hAl : A ∈ large L := mem_filter.mpr ⟨hAL, by omega⟩
  have hBl : B ∈ large L := mem_filter.mpr ⟨hBL, by omega⟩
  let W := A ∪ B
  let O := (univ : Block) \ W
  let K := large L \ {A,B}
  let d (v : Point) := (near L v).card
  have hW : 9 ≤ W.card ∧ W.card ≤ 10 := by
    have hu := card_union_add_card_inter A B
    have hi := hlin A hAL B hBL hAB
    dsimp only [W]
    omega
  have hO : O.card = 12 - W.card := by
    simp [O, card_sdiff_of_subset (subset_univ W)]
  have hOw : ∀ v, v ∈ O ↔ v ∉ W := by simp [O]
  have hdegree (v : Point) : d v = (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
    rw [show d v = (inc (pairs L) v).card from near_card L v]
    simp [inc, pairs, filter_filter]
  have hd (v : Point) : d v + wt L v = 11 := by
    have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
    rw [hdegree v]
    simpa [wt, inc, large, weight, filter_filter] using h
  have hd9 (v : Point) : d v ≤ 9 := by
    rw [hdegree v]
    exact E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw v
  have hK (b : Block) (hb : b ∈ K) :
      b ∈ large L ∧ b ≠ A ∧ b ≠ B ∧ b.card ≤ 4 := by
    obtain ⟨hbL, hbAB⟩ := mem_sdiff.mp hb
    have hne : b ≠ A ∧ b ≠ B := by simpa using hbAB
    have hmax := hle5 b (mem_filter.mp hbL).1
    refine ⟨hbL,hne.1,hne.2,?_⟩
    by_contra hn
    have hb5 : b ∈ L.filter (fun b => b.card = 5) :=
      mem_filter.mpr ⟨(mem_filter.mp hbL).1, by omega⟩
    exact hbAB (hfive ▸ hb5)
  have hKW b (hb : b ∈ K) : (b ∩ W).card ≤ 2 := by
    obtain ⟨hbL,hba,hbb,_⟩ := hK b hb
    have ha := hlin b (mem_filter.mp hbL).1 A hAL hba
    have hb' := hlin b (mem_filter.mp hbL).1 B hBL hbb
    dsimp only [W]
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (by omega)
  have hpart (b : Block) : (b ∩ O).card + (b ∩ W).card = b.card := by
    have he : b ∩ O = b \ W := by ext v; simp [hOw]
    rw [he, card_sdiff_add_card_inter]
  have hKO b (hb : b ∈ K) : (b ∩ O).Nonempty := by
    have h3 := (mem_filter.mp (hK b hb).1).2
    have h2 := hKW b hb
    have hh := hpart b
    exact card_pos.mp (by omega)
  have hincO (v : Point) (hv : v ∈ O) : inc (large L) v = inc K v := by
    have hv' := (hOw v).mp hv
    ext b
    simp only [inc, K, mem_filter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hb, hvm⟩
      refine ⟨⟨hb, ?_⟩,hvm⟩
      rintro (rfl | rfl)
      · exact hv' (mem_union_left B hvm)
      · exact hv' (mem_union_right A hvm)
    · tauto
  have hex : 13 ≤ ∑ b ∈ K, excess b := by
    have hs := E19H4Analytic.sum_excess_add_card L hsize hlin hcov
    change (∑ b ∈ L, excess b) + L.card = 66 at hs
    have hABsub : ({A,B} : Space) ⊆ large L := pair_sub hAl hBl
    have hsplit := sum_sdiff hABsub (f := excess)
    change (∑ b ∈ K, excess b) + ∑ b ∈ ({A,B} : Space), excess b = _ at hsplit
    rw [sum_insert (by simpa using hAB), sum_singleton] at hsplit
    have h5 : excess A = 9 ∧ excess B = 9 := by simp [excess,hAc,hBc]; decide
    have hsmall : ∑ b ∈ L \ large L, excess b = 0 := by
      apply sum_eq_zero
      intro b hb
      obtain ⟨hbL,hbn⟩ := mem_sdiff.mp hb
      have h2 := hsize b hbL
      have h3 : ¬ 3 ≤ b.card := fun h => hbn (mem_filter.mpr ⟨hbL,h⟩)
      have hc2 : b.card = 2 := by omega
      simp [excess,hc2]
    have htotal := sum_sdiff (filter_subset (fun b => 3 ≤ b.card) L) (f := excess)
    change (∑ b ∈ L \ large L, excess b) + (∑ b ∈ large L, excess b) =
      (∑ b ∈ L, excess b) at htotal
    rw [hsmall,zero_add,← hsplit] at htotal
    rw [← htotal] at hs
    omega
  -- Every other large block contributes its excess to the weight outside the two blocks.
  have hsumO : 13 ≤ ∑ v ∈ O, wt L v := by
    calc
      13 ≤ ∑ b ∈ K, excess b := hex
      _ ≤ ∑ b ∈ K, (b ∩ O).card * weight b := sum_le_sum fun b hb => by
        have h3 := (mem_filter.mp (hK b hb).1).2
        have h4 := (hK b hb).2.2.2
        have hpart := hpart b
        have hKW := hKW b hb
        have hh : b.card = 3 ∨ b.card = 4 := by omega
        rcases hh with h | h
        · simp only [weight, excess, h]
          change 2 ≤ (b ∩ O).card * 2
          omega
        · simp only [weight, excess, h]
          change 5 ≤ (b ∩ O).card * 3
          omega
      _ = ∑ v ∈ O, wt L v := by
        rw [← sum_inc]
        exact sum_congr rfl fun v hv => by rw [wt, hincO v hv]
  have hlow : ∃ z ∈ O, d z ≤ 6 := by
    by_contra hn
    have hle : (∑ v ∈ O, wt L v) ≤ ∑ _v ∈ O, 4 := sum_le_sum fun v hv => by
      have := hd v
      by_contra h
      exact hn ⟨v,hv,by omega⟩
    simp only [sum_const, smul_eq_mul] at hle
    omega
  -- Two degree-nine points would allow at most six other blocks, all triples.
  have huniq9 : ∀ x ∈ O, ∀ y ∈ O, d x = 9 → d y = 9 → x = y := by
    intro x hx y hy hdx hdy
    by_contra hxy
    obtain ⟨z,hz,hdz⟩ := hlow
    have hzx : z ≠ x := by rintro rfl; omega
    have hzy : z ≠ y := by rintro rfl; omega
    have hOeq : O = {x,y,z} := by
      symm
      apply eq_of_subset_of_card_le
      · intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · have hh : ({x,y,z} : Block).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxy, Ne.symm hzx]), card_pair (Ne.symm hzy)]
        rw [hh]
        omega
    have hW9 : W.card = 9 := by
      have hh : O.card = 3 := by rw [hOeq, card_insert_of_notMem (by simp [hxy, Ne.symm hzx]), card_pair (Ne.symm hzy)]
      omega
    have hABi : (A ∩ B).card = 1 := by have := card_union_add_card_inter A B; dsimp [W] at hW9; omega
    have hA4 : (A \ B).card = 4 := by rw [card_sdiff, inter_comm]; omega
    have h8 (v : Point) (hv : d v = 9) := E19H1H2Analytic.unique_block_of_deg_L2_ge_8 L
      hsize hlin hcov hw v (by rw [← hdegree v, hv]; decide)
    have hK3 b (hb : b ∈ K) : b.card = 3 := by
      have hb3 := (mem_filter.mp (hK b hb).1).2
      by_contra hn
      have hcard : b.card = 4 := by have := (hK b hb).2.2.2; omega
      have hX (v : Point) (hv : d v = 9) : v ∉ b := by
        intro hvm
        have hh := (h8 v hv).2 b (hK b hb).1 hvm
        rw [← hdegree v, hv, hcard] at hh
        omega
      have hsub : b ∩ O ⊆ {z} := by
        intro v hv
        obtain ⟨hvb,hvO⟩ := mem_inter.mp hv
        rw [hOeq] at hvO
        simp only [mem_insert, mem_singleton] at hvO ⊢
        rcases hvO with h | h | h
        · exact (hX x hdx (h ▸ hvb)).elim
        · exact (hX y hdy (h ▸ hvb)).elim
        · exact h
      have hh := card_le_card hsub
      simp only [card_singleton] at hh
      have := hKW b hb
      have := hpart b
      omega
    let K0 := K.filter (fun b => x ∉ b ∧ y ∉ b)
    have hK0A (b : Block) (hb : b ∈ K0) : (b ∩ (A \ B)).Nonempty := by
      obtain ⟨hbK,hbx,hby⟩ := mem_filter.mp hb
      obtain ⟨v,hv⟩ := hKO b hbK
      obtain ⟨hvb,hvO⟩ := mem_inter.mp hv
      have hvz : v = z := by rw [hOeq] at hvO; simpa [show v ≠ x from fun h => hbx (h ▸ hvb),
        show v ≠ y from fun h => hby (h ▸ hvb)] using hvO
      by_contra hn
      have hsub : b ⊆ insert z B := by
        intro u hu
        by_cases huo : u ∈ O
        · rw [hOeq] at huo
          simp only [mem_insert, mem_singleton] at huo
          rcases huo with rfl | rfl | rfl
          · exact (hbx hu).elim
          · exact (hby hu).elim
          · exact mem_insert_self _ _
        · have huW : u ∈ W := by simpa [hOw] using huo
          refine mem_insert_of_mem ?_
          rcases mem_union.mp huW with hua | hub
          · by_contra hnb
            exact hn ⟨u, mem_inter.mpr ⟨hu,mem_sdiff.mpr ⟨hua,hnb⟩⟩⟩
          · exact hub
      have hsub' : b.erase z ⊆ b ∩ B := by
        intro u hu
        obtain ⟨huz,hub⟩ := mem_erase.mp hu
        exact mem_inter.mpr ⟨hub,(mem_insert.mp (hsub hub)).resolve_left huz⟩
      have hh := card_le_card hsub'
      rw [card_erase_of_mem (hvz ▸ hvb), hK3 b hbK] at hh
      have hh' := hlin b (mem_filter.mp (hK b hbK).1).1 B hBL (hK b hbK).2.2.1
      omega
    have hK04 : K0.card ≤ 4 := by
      have hzmem (b : Block) (hb : b ∈ K0) : z ∈ b := by
        obtain ⟨v,hv⟩ := hKO b (mem_filter.mp hb).1
        obtain ⟨hvb,hvO⟩ := mem_inter.mp hv
        rw [hOeq] at hvO
        simp only [mem_insert, mem_singleton] at hvO
        rcases hvO with rfl | rfl | rfl
        · exact ((mem_filter.mp hb).2.1 hvb).elim
        · exact ((mem_filter.mp hb).2.2 hvb).elim
        · exact hvb
      have hDis : (K0 : Set Block).PairwiseDisjoint (fun b => b ∩ (A \ B)) := by
        intro e he f hf hef
        change Disjoint (e ∩ (A \ B)) (f ∩ (A \ B))
        rw [Finset.disjoint_left]
        intro u hue huf
        obtain ⟨hue,huA⟩ := mem_inter.mp hue
        have huf := (mem_inter.mp huf).1
        have huz : u ≠ z := by
          intro heq
          have huA' := (mem_sdiff.mp huA).1
          rw [heq] at huA'
          exact (hOw z).mp hz (mem_union_left B huA')
        have hsub := pair_sub (mem_inter.mpr ⟨hue,huf⟩)
          (mem_inter.mpr ⟨hzmem e he,hzmem f hf⟩)
        have hcard := card_le_card hsub
        rw [card_pair huz] at hcard
        have hlin' := hlin e (mem_filter.mp (hK e (mem_filter.mp he).1).1).1
          f (mem_filter.mp (hK f (mem_filter.mp hf).1).1).1 hef
        omega
      calc
        K0.card = ∑ _b ∈ K0, 1 := by simp
        _ ≤ ∑ b ∈ K0, (b ∩ (A \ B)).card := sum_le_sum fun b hb => card_pos.mpr (hK0A b hb)
        _ = (K0.biUnion fun b => b ∩ (A \ B)).card := (card_biUnion hDis).symm
        _ ≤ (A \ B).card := card_le_card (fun u hu => by
          obtain ⟨e,he,hue⟩ := mem_biUnion.mp hu
          exact (mem_inter.mp hue).2)
        _ = 4 := hA4
    have hsub : K ⊆ K0 ∪ (inc (large L) x ∪ inc (large L) y) := by
      intro b hb
      have h := (hK b hb).1
      by_cases hx' : x ∈ b
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,hx'⟩))
      · by_cases hy' : y ∈ b
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,hy'⟩))
        · exact mem_union_left _ (mem_filter.mpr ⟨hb,hx',hy'⟩)
    have hK6 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have hx1 := (h8 x hdx).1
    have hy1 := (h8 y hdy).1
    change (inc (large L) x).card = 1 at hx1
    change (inc (large L) y).card = 1 at hy1
    have hs : (∑ b ∈ K, excess b) = K.card * 2 := by
      calc
        _ = ∑ _b ∈ K, 2 := sum_congr rfl fun b hb => by simp [excess,hK3 b hb]
        _ = _ := by simp
    omega
  obtain ⟨x,y,hx,hy,hxy,hy8,hothers⟩ :
      ∃ x y, x ∈ O ∧ y ∈ O ∧ x ≠ y ∧ d y ≤ 8 ∧
        ∀ v ∈ O, v ≠ x → v ≠ y → d v ≤ 6 := by
    obtain ⟨z,hz,hdz⟩ := hlow
    have he := card_erase_add_one hz
    by_cases hcard : (O.erase z).card = 2
    · obtain ⟨u,v,huv,heq⟩ := card_eq_two.mp hcard
      have hu : u ∈ O := mem_of_mem_erase (by rw [heq]; simp)
      have hv : v ∈ O := mem_of_mem_erase (by rw [heq]; simp)
      have helim (w : Point) (hwO : w ∈ O) (hwu : w ≠ u) (hwv : w ≠ v) : d w ≤ 6 := by
        by_cases hwz : w = z
        · simpa [hwz] using hdz
        · have hm := mem_erase.mpr ⟨hwz,hwO⟩
          rw [heq] at hm
          simp [hwu,hwv] at hm
      by_cases hv8 : d v ≤ 8
      · exact ⟨u,v,hu,hv,huv,hv8,helim⟩
      · have hu8 : d u ≤ 8 := by
          have := hd9 u
          have := hd9 v
          by_contra hn
          exact huv (huniq9 u hu v hv (by omega) (by omega))
        exact ⟨v,u,hv,hu,huv.symm,hu8,fun w hw h1 h2 => helim w hw h2 h1⟩
    · have he1 : (O.erase z).card = 1 := by omega
      obtain ⟨u,hu⟩ := card_eq_one.mp he1
      have hu' : u ∈ O.erase z := by rw [hu]; simp
      refine ⟨u,z,mem_of_mem_erase hu',hz,(mem_erase.mp hu').1,by omega,?_⟩
      intro v hv h1 h2
      have hv' := mem_erase.mpr ⟨h2,hv⟩
      rw [hu] at hv'
      exact (h1 (mem_singleton.mp hv')).elim
  let a := c ⟨A,hAl⟩
  let b := c ⟨B,hBl⟩
  let F (i : Fin 5) := (large L).filter (fun e => ∃ he : e ∈ large L, c ⟨e,he⟩ = i)
  let S (i : Fin 5) := (F i).biUnion id
  let D : Finset (Fin 5) := univ \ {a,b}
  have hD : 3 ≤ D.card := by
    have hp := card_insert_le a ({b} : Finset (Fin 5))
    have hh := card_sdiff_add_card_eq_card (subset_univ ({a,b} : Finset (Fin 5)))
    simp only [card_singleton] at hp
    change D.card + ({a,b} : Finset (Fin 5)).card = 5 at hh
    omega
  have hS (e : ↑(large L)) : e.val ⊆ S (c e) := fun v hv =>
    mem_biUnion.mpr ⟨e.val,mem_filter.mpr ⟨e.property,e.property,rfl⟩,hv⟩
  have hFD i (hi : i ∈ D) : F i ⊆ K := by
    intro e he
    obtain ⟨heL,heL',hc'⟩ := mem_filter.mp he
    have hn := (mem_sdiff.mp hi).2
    refine mem_sdiff.mpr ⟨heL,?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hn (by rw [← hc']; simp [a])
    · exact hn (by rw [← hc']; simp [b])
  have hFdis (i : Fin 5) (e f : Block) (he : e ∈ F i) (hf : f ∈ F i) (hne : e ≠ f) :
      Disjoint e f := by
    obtain ⟨_,he',hec⟩ := mem_filter.mp he
    obtain ⟨_,hf',hfc⟩ := mem_filter.mp hf
    rw [Finset.disjoint_left]
    intro v hve hvf
    exact hc ⟨e,he'⟩ ⟨f,hf'⟩ (fun h => hne (congrArg Subtype.val h))
      ⟨v,mem_inter.mpr ⟨hve,hvf⟩⟩ (hec.trans hfc.symm)
  let C (v : Point) := D.filter (fun i => v ∉ S i)
  let P (v : Point) (i : Fin 5) := (near L v ∩ W) \ S i
  have hC (v : Point) : 3 ≤ (C v).card + (inc (large L) v).card := by
    let Bad := D.filter (fun i => v ∈ S i)
    let G (e : ↑(inc (large L) v)) : Fin 5 := c ⟨e.val,(mem_filter.mp e.property).1⟩
    have hbad : Bad.card ≤ (inc (large L) v).card := by
      have hsub : Bad ⊆ (inc (large L) v).attach.image G := by
        intro i hi
        obtain ⟨e,he,hve⟩ := mem_biUnion.mp (mem_filter.mp hi).2
        obtain ⟨heL,heL',hce⟩ := mem_filter.mp he
        let e' : ↑(inc (large L) v) := ⟨e,mem_filter.mpr ⟨heL,hve⟩⟩
        exact mem_image.mpr ⟨e',mem_attach _ _,hce⟩
      calc
        _ ≤ ((inc (large L) v).attach.image G).card := card_le_card hsub
        _ ≤ (inc (large L) v).attach.card := card_image_le
        _ = _ := card_attach
    have h := card_filter_add_card_filter_not (s := D) (fun i => v ∈ S i)
    change Bad.card + (C v).card = D.card at h
    omega
  have hcount (v : Point) : 2 * (inc (large L) v).card ≤ wt L v := by
    calc
      _ = ∑ _e ∈ inc (large L) v, 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun e he => by
        have := (mem_filter.mp (mem_filter.mp he).1).2
        simp only [weight]
        omega
  -- A usable color covers at most two points of W per other outside point.
  have hP (v : Point) (hv : v ∈ O) (i : Fin 5) (hi : i ∈ C v) :
      d v - 6 ≤ (P v i).card := by
    obtain ⟨hiD,hvi⟩ := mem_filter.mp hi
    have hFo (e : Block) (he : e ∈ F i) : (e ∩ (O.erase v)).Nonempty := by
      obtain ⟨w,hw⟩ := hKO e (hFD i hiD he)
      obtain ⟨hwe,hwO⟩ := mem_inter.mp hw
      refine ⟨w,mem_inter.mpr ⟨hwe,mem_erase.mpr ⟨?_,hwO⟩⟩⟩
      rintro rfl
      exact hvi (mem_biUnion.mpr ⟨e,he,hwe⟩)
    have hFc : (F i).card ≤ (O.erase v).card := by
      have hDis : (F i : Set Block).PairwiseDisjoint (fun e => e ∩ O.erase v) := by
        intro e he f hf hne
        exact (hFdis i e f he hf hne).mono inter_subset_left inter_subset_left
      calc
        (F i).card = ∑ _e ∈ F i, 1 := by simp
        _ ≤ ∑ e ∈ F i, (e ∩ O.erase v).card := sum_le_sum fun e he => card_pos.mpr (hFo e he)
        _ = ((F i).biUnion fun e => e ∩ O.erase v).card := (card_biUnion hDis).symm
        _ ≤ _ := card_le_card (fun w hw => by
          obtain ⟨e,he,hwe⟩ := mem_biUnion.mp hw
          exact (mem_inter.mp hwe).2)
    have hSw : (W ∩ S i).card ≤ 2 * (F i).card := by
      have he : W ∩ S i = (F i).biUnion (fun e => e ∩ W) := by
        ext w
        simp only [S,mem_inter,mem_biUnion,id_eq]
        constructor
        · rintro ⟨hw,e,he,hwe⟩
          exact ⟨e,he,hwe,hw⟩
        · rintro ⟨e,he,hwe,hw⟩
          exact ⟨hw,e,he,hwe⟩
      rw [he]
      calc
        _ ≤ ∑ e ∈ F i, (e ∩ W).card := card_biUnion_le
        _ ≤ ∑ _e ∈ F i, 2 := sum_le_sum fun e he => hKW e (hFD i hiD he)
        _ = _ := by simp [mul_comm]
    have hnearo : near L v \ W ⊆ O.erase v := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).2.1,
        (hOw w).mpr (mem_sdiff.mp hw).2⟩
    have hnearc := card_le_card hnearo
    have he := card_erase_add_one hv
    have hpart' := card_sdiff_add_card_inter (near L v) W
    have hp := card_sdiff_add_card_inter (near L v ∩ W) (S i)
    have hsub : ((near L v ∩ W) ∩ S i).card ≤ (W ∩ S i).card :=
      card_le_card (fun w hw => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hw).1).2,(mem_inter.mp hw).2⟩)
    change (P v i).card + _ = _ at hp
    change _ + _ = d v at hpart'
    omega
  have hCy : d y - 6 ≤ (C y).card := by
    have := hC y
    have := hcount y
    have := hd y
    omega
  obtain ⟨Iy,hIy,hIyc,fy,hfy,hyP⟩ := star (C y) (P y) (d y - 6) hCy (hP y hy)
  let Q (i : Fin 5) : Block := if hi : i ∈ Iy then {fy ⟨i,hi⟩} else ∅
  have hQ i : (Q i).card ≤ 1 := by dsimp only [Q]; split_ifs <;> simp
  have hCx : d x - 7 ≤ (C x).card := by
    have := hC x
    have := hcount x
    have := hd x
    have := hd9 x
    omega
  have hPx i (hi : i ∈ C x) : d x - 7 ≤ ((P x i) \ Q i).card := by
    have := hP x hx i hi
    have := hQ i
    have := le_card_sdiff (Q i) (P x i)
    omega
  obtain ⟨Ix,hIx,hIxc,fx,hfx,hxP⟩ := star (C x) (fun i => P x i \ Q i) (d x - 7) hCx hPx
  let J (v : Point) (I : Finset (Fin 5)) (f : I → Point) (i : Fin 5) : Space :=
    if hi : i ∈ I then {{v, f ⟨i,hi⟩}} else ∅
  let X := J x Ix fx
  let Y := J y Iy fy
  let H (i : Fin 5) := X i ∪ Y i
  have hJmem (v : Point) (I : Finset (Fin 5)) (f : I → Point) (i : Fin 5) (e : Block) :
      e ∈ J v I f i ↔ ∃ hi : i ∈ I, e = {v,f ⟨i,hi⟩} := by
    by_cases hi : i ∈ I <;> simp [J,hi]
  have hstarData (v : Point) (I : Finset (Fin 5)) (f : I → Point)
      (hI : I ⊆ C v) (hfP : ∀ i : I, f i ∈ P v i) :
      ∀ i, ∀ e ∈ J v I f i, e ∈ pairs L ∧ v ∈ e ∧ Disjoint (S i) e := by
    intro i e he
    obtain ⟨hi,rfl⟩ := (hJmem v I f i e).mp he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (hfP ⟨i,hi⟩)
    have h3 := (mem_filter.mp (mem_inter.mp h1).1).2.2
    refine ⟨h3,by simp,?_⟩
    rw [Finset.disjoint_left]
    intro w hw hwe
    simp only [mem_insert,mem_singleton] at hwe
    rcases hwe with rfl | rfl
    · exact (mem_filter.mp (hI hi)).2 hw
    · exact h2 hw
  have hxData := hstarData x Ix fx hIx (fun i => (mem_sdiff.mp (hxP i)).1)
  have hyData := hstarData y Iy fy hIy hyP
  have hHData i e (he : e ∈ H i) : e ∈ pairs L ∧ Disjoint (S i) e := by
    rcases mem_union.mp he with he | he
    · exact ⟨(hxData i e he).1,(hxData i e he).2.2⟩
    · exact ⟨(hyData i e he).1,(hyData i e he).2.2⟩
  have hHMatch i : ∀ e ∈ H i, ∀ f ∈ H i, e ≠ f → Disjoint e f := by
    have hdxy (e f : Block) (he : e ∈ X i) (hf : f ∈ Y i) : Disjoint e f := by
      obtain ⟨hi,rfl⟩ := (hJmem _ _ _ _ _).mp he
      obtain ⟨hj,rfl⟩ := (hJmem _ _ _ _ _).mp hf
      have hfxW := (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp (hxP ⟨i,hi⟩)).1).1).2
      have hfyW := (mem_inter.mp (mem_sdiff.mp (hyP ⟨i,hj⟩)).1).2
      have hff : fx ⟨i,hi⟩ ≠ fy ⟨i,hj⟩ := by
        have hh := (mem_sdiff.mp (hxP ⟨i,hi⟩)).2
        simpa [Q,hj] using hh
      have hxf : x ≠ fy ⟨i,hj⟩ := fun h => (hOw x).mp hx (h.symm ▸ hfyW)
      have hyf : fx ⟨i,hi⟩ ≠ y := fun h => (hOw y).mp hy (h ▸ hfxW)
      rw [Finset.disjoint_left]
      intro w hw hww
      simp only [mem_insert,mem_singleton] at hw hww
      rcases hw with rfl | rfl <;> rcases hww with hh | hh
      · exact hxy hh
      · exact hxf hh
      · exact hyf hh
      · exact hff hh
    have hJs (v : Point) (I : Finset (Fin 5)) (f : I → Point) : (J v I f i).card ≤ 1 := by
      dsimp only [J]; split_ifs <;> simp
    intro e he f hf hn
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact (hn (card_le_one.mp (hJs x Ix fx) e he f hf)).elim
    · exact hdxy e f he hf
    · exact (hdxy f e hf he).symm
    · exact (hn (card_le_one.mp (hJs y Iy fy) e he f hf)).elim
  have hOne (v : Point) (hv : v ∈ W) : ∃ e ∈ large L, v ∈ e ∧
      (e = A ∨ e = B) ∧ (d v = 7 → ∀ f ∈ large L, v ∈ f → f = e) := by
    obtain ⟨e,hel,h5,hve⟩ : ∃ e ∈ large L, (e = A ∨ e = B) ∧ v ∈ e := by
      rcases mem_union.mp hv with hv | hv
      · exact ⟨A,hAl,Or.inl rfl,hv⟩
      · exact ⟨B,hBl,Or.inr rfl,hv⟩
    refine ⟨e,hel,hve,h5,?_⟩
    intro h7 f hfl hvf
    have he : e ∈ inc (large L) v := mem_filter.mpr ⟨hel,hve⟩
    have hf : f ∈ inc (large L) v := mem_filter.mpr ⟨hfl,hvf⟩
    have he4 : weight e = 4 := by rcases h5 with rfl | rfl <;> simp [weight,hAc,hBc]
    by_contra hn
    have hsub : ({e,f} : Space) ⊆ inc (large L) v := pair_sub he hf
    have hh := sum_le_sum_of_subset_of_nonneg hsub (f := weight) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using Ne.symm hn),sum_singleton,he4] at hh
    change 4 + weight f ≤ wt L v at hh
    have h3 := (mem_filter.mp hfl).2
    have hd' := hd v
    simp only [weight] at hh
    omega
  have hWdeg (v : Point) (hv : v ∈ W) : d v ≤ 7 := by
    obtain ⟨e,he,hve,hep,_⟩ := hOne v hv
    have he4 : weight e = 4 := by rcases hep with rfl | rfl <;> simp [weight,hAc,hBc]
    have hm : e ∈ inc (large L) v := mem_filter.mpr ⟨he,hve⟩
    have hh := single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) hm
    change weight e ≤ wt L v at hh
    have := hd v
    omega
  -- Tight points in W belong only to their size-five block.
  let T := W.filter (fun v => d v = 7 ∧ ∀ i, v ∉ (H i).biUnion id)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
  have hTfree : Disjoint (S j) T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    obtain ⟨hvw,hv7,_⟩ := mem_filter.mp hvT
    obtain ⟨e,he,hve,heAB,huniq⟩ := hOne v hvw
    obtain ⟨f,hf,hvf⟩ := mem_biUnion.mp hvS
    have hfK := hFD j hj hf
    have heq := huniq hv7 f (hK f hfK).1 hvf
    rcases heAB with h | h
    · exact (hK f hfK).2.1 (heq.trans h)
    · exact (hK f hfK).2.2.1 (heq.trans h)
  have htwo : ∀ e ∈ pairs L, e.card = 2 := fun e he => (mem_filter.mp he).2
  obtain ⟨M,hME,hMT,hMmatch,hMmax⟩ :=
    E19H1H2Analytic.exists_maximal_matching (pairs L) htwo T.card T rfl
  let N (i : Fin 5) := H i ∪ (if i = j then M else ∅)
  let U := (univ : Finset (Fin 5)).biUnion N
  let R (v : Point) := inc (pairs L) v \ U
  have hHU i e (he : e ∈ H i) : e ∈ U :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ he⟩
  have hMU e (he : e ∈ M) : e ∈ U := by
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_union_right _ ?_⟩
    simpa using he
  have hres (v : Point) : (R v).card + (inc (pairs L) v ∩ U).card = d v := by
    rw [show d v = (inc (pairs L) v).card from near_card L v]
    exact card_sdiff_add_card_inter _ _
  have hHits (v : Point) (I : Finset (Fin 5)) (f : I → Point) (hf : Function.Injective f)
      (hp : ∀ i : I, f i ∈ near L v)
      (hU : ∀ i : I, ({v, f i} : Block) ∈ U) :
      I.card ≤ (inc (pairs L) v ∩ U).card := by
    have hh : (univ : Finset I).card ≤ (inc (pairs L) v ∩ U).card := by
      refine card_le_card_of_injOn (fun i : I => {v,f i}) ?_ ?_
      · intro i _
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hp i)).2.2,by simp⟩,hU i⟩
      · intro i _ k _ he
        apply hf
        change ({v,f i} : Block) = {v,f k} at he
        have hh : f i ∈ ({v,f k} : Block) := he ▸ (by simp : f i ∈ ({v,f i} : Block))
        simpa [(mem_filter.mp (hp i)).2.1] using hh
    simpa using hh
  have hRx : (R x).card ≤ 7 := by
    have hh := hHits x Ix fx hfx
      (fun i => (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp (hxP i)).1).1).1)
      (fun i => hHU i _ (mem_union_left _ ((hJmem _ _ _ _ _).mpr ⟨i.property,rfl⟩)))
    have := hres x
    omega
  have hRy : (R y).card ≤ 6 := by
    have hh := hHits y Iy fy hfy
      (fun i => (mem_inter.mp (mem_sdiff.mp (hyP i)).1).1)
      (fun i => hHU i _ (mem_union_right _ ((hJmem _ _ _ _ _).mpr ⟨i.property,rfl⟩)))
    have := hres y
    omega
  have hRs (v : Point) (hv : v ∈ W) (hR : (R v).card = 7) : v ∈ T \ M.biUnion id := by
    have hn := hres v
    have hd' := hWdeg v hv
    have h0 : (inc (pairs L) v ∩ U).card = 0 := by omega
    have hnone (e : Block) (he : e ∈ pairs L) (hve : v ∈ e) (heu : e ∈ U) : False := by
      have hm : e ∈ inc (pairs L) v ∩ U := mem_inter.mpr ⟨mem_filter.mpr ⟨he,hve⟩,heu⟩
      have := card_pos.mpr ⟨e,hm⟩
      omega
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,by omega,?_⟩,?_⟩
    · intro i hi
      obtain ⟨e,he,hve⟩ := mem_biUnion.mp hi
      exact hnone e (hHData i e he).1 hve (hHU i e he)
    · intro hm
      obtain ⟨e,he,hve⟩ := mem_biUnion.mp hm
      exact hnone e (hME he) hve (hMU e he)
  have hRt (v : Point) (hv : v ∉ W) (hr : (R v).card = 7) : v = x := by
    have hvO := (hOw v).mpr hv
    by_contra hn
    have hne : v ≠ y := by rintro rfl; omega
    have := hothers v hvO hn hne
    have := hres v
    omega
  have hNo (v w : Point) (hv : v ∈ T \ M.biUnion id) (hw' : w ∈ T \ M.biUnion id) : ({v,w} : Block) ∉ pairs L := by
    intro hp
    exact hMmax _ hp (pair_sub hv hw')
  have heqR (v : Point) : R v = (L.filter fun e => e.card = 2 ∧ v ∈ e) \ U := by
    simp [R,inc,pairs,filter_filter]
  refine E19H1H2Analytic.color_of_match_absorb_fournier_12 L hsize 5 (by omega) c N hc ?_ ?_ ?_ ?_
  · intro i e he f hf hn
    obtain he | he := mem_union.mp he
    · obtain hf | hf := mem_union.mp hf
      · exact hHMatch i e he f hf hn
      · have hfj : i = j := by by_contra h; simp [h] at hf
        subst i
        simp only [if_pos rfl] at hf
        rw [Finset.disjoint_left]
        intro v hve hvf
        exact (mem_filter.mp (hMT f hf hvf)).2.2 _ (mem_biUnion.mpr ⟨e,he,hve⟩)
    · have hej : i = j := by by_contra h; simp [h] at he
      subst i
      simp only [if_pos rfl] at he
      obtain hf | hf := mem_union.mp hf
      · rw [Finset.disjoint_left]
        intro v hve hvf
        exact (mem_filter.mp (hMT e he hve)).2.2 _ (mem_biUnion.mpr ⟨f,hf,hvf⟩)
      · simp only [if_pos rfl] at hf
        exact hMmatch e he f hf hn
  · intro e f hf
    obtain hf | hf := mem_union.mp hf
    · exact (hHData _ _ hf).2.mono_left (hS e)
    · have hfj : c e = j := by by_contra h; simp [h] at hf
      rw [if_pos hfj] at hf
      apply Disjoint.mono (hS e) (hMT f hf)
      rw [hfj]
      exact hTfree
  · intro v
    change 5 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card ≤ 12
    rw [← heqR]
    by_cases h1 : v ∈ W
    · have := hWdeg v h1
      have := hres v
      omega
    · by_cases hx' : v = x
      · subst v; omega
      · by_cases hy' : v = y
        · subst v; omega
        · have := hothers v ((hOw v).mpr h1) hx' hy'
          have := hres v
          omega
  · intro Z hZ hne
    have ht (v : Point) (hv : v ∈ Z) : (R v).card = 7 := by
      have hh := (mem_filter.mp (hZ hv)).2
      change 5 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card = 12 at hh
      rw [← heqR] at hh
      omega
    by_cases hz : (Z ∩ W).Nonempty
    · obtain ⟨v,hv⟩ := hz
      obtain ⟨hvZ,hvW⟩ := mem_inter.mp hv
      refine ⟨v,hvZ,card_le_one.mpr ?_⟩
      have heq (e : Block) (he : e ∈ (((pairs L) \ U).filter fun e => v ∈ e ∧ e ⊆ Z)) :
          e = {v,x} := by
        obtain ⟨heE,hve,heZ⟩ := mem_filter.mp he
        have hep := (mem_sdiff.mp heE).1
        obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (htwo e hep)
        have haux (w : Point) (hwZ : w ∈ Z) (hp : ({v,w} : Block) ∈ pairs L) : w = x := by
          by_cases hwW : w ∈ W
          · exact (hNo v w (hRs v hvW (ht v hvZ)) (hRs w hwW (ht w hwZ)) hp).elim
          · exact hRt w hwW (ht w hwZ)
        simp only [mem_insert,mem_singleton] at hve
        rcases hve with rfl | rfl
        · rw [haux b (heZ (by simp)) hep]
        · rw [pair_comm a v] at hep ⊢
          rw [haux a (heZ (by simp)) hep]
      intro e he f hf
      exact (heq e he).trans (heq f hf).symm
    · obtain ⟨v,hv⟩ := hne
      refine ⟨v,hv,?_⟩
      have hsub : Z ⊆ {x} := by
        intro u hu
        exact mem_singleton.mpr (hRt u (fun hw => hz ⟨u,mem_inter.mpr ⟨hu,hw⟩⟩) (ht u hu))
      have hemp : (((pairs L) \ U).filter fun e => v ∈ e ∧ e ⊆ Z) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heE,_,heZ⟩ := mem_filter.mp he
        have h2 := htwo e (mem_sdiff.mp heE).1
        have hh := card_le_card (heZ.trans hsub)
        simp only [card_singleton] at hh
        omega
      rw [show L.filter (fun e => e.card = 2) = pairs L from rfl]
      change (((pairs L) \ U).filter fun e => v ∈ e ∧ e ⊆ Z).card ≤ 1
      simp [hemp]

end E19TwoPentads

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro L hsize hlin hcov hle5 hn5 _ h35 _ _ hw _ hc _
  obtain ⟨c,hc⟩ := hc
  exact E19TwoPentads.solve L hsize hlin hcov hle5 hn5 h35 hw c hc
