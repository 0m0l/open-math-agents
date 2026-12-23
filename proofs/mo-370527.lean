import OMAStatements.S_mo_370527

open OMA.S_mo_370527
open Finset SimpleGraph

namespace OMA.P_mo_370527

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)

noncomputable def hood (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x => x ∈ S ∨ ∃ y ∈ S, H.Adj x y)

@[simp] lemma mem_hood {S : Finset V} {x : V} :
    x ∈ hood H S ↔ x ∈ S ∨ ∃ y ∈ S, H.Adj x y := by
  classical
  simp [hood]

lemma sub_hood (S : Finset V) : S ⊆ hood H S :=
  fun _ hx => (mem_hood H).2 (Or.inl hx)

lemma hood_mono {S T : Finset V} (h : S ⊆ T) : hood H S ⊆ hood H T := by
  intro x hx
  rcases (mem_hood H).1 hx with hx | ⟨y, hy, ha⟩
  · exact (mem_hood H).2 (Or.inl (h hx))
  · exact (mem_hood H).2 (Or.inr ⟨y, h hy, ha⟩)

noncomputable def dead (S : Finset V) : Finset V := by
  classical
  exact (hood H S \ S).filter (fun x => ∀ y, H.Adj x y → y ∈ hood H S)

@[simp] lemma mem_dead {S : Finset V} {x : V} :
    x ∈ dead H S ↔ (x ∈ hood H S ∧ x ∉ S) ∧
        ∀ y, H.Adj x y → y ∈ hood H S := by
  classical
  simp [dead]

lemma dead_mono {S T : Finset V} (h : S ⊆ T)
    (hd : ∀ x ∈ dead H S, x ∉ T) : dead H S ⊆ dead H T := by
  intro x hx
  obtain ⟨⟨hxT, hxS⟩, hh⟩ := (mem_dead H).1 hx
  exact (mem_dead H).2 ⟨⟨hood_mono H h hxT, hd x hx⟩,
    fun y hy => hood_mono H h (hh y hy)⟩

lemma conn_insert {S : Finset V} (hc : (H.induce (S : Set V)).Connected)
    {x : V} (hx : x ∈ hood H S) :
    (H.induce ((insert x S : Finset V) : Set V)).Connected := by
  classical
  by_cases h : x ∈ S
  · have heq : insert x S = S := insert_eq_of_mem h
    rw [heq]
    exact hc
  obtain ⟨y, hy, ha⟩ := ((mem_hood H).1 hx).resolve_left h
  have hs : ((insert x S : Finset V) : Set V) = (S : Set V) ∪ {x} := by
    ext z; simp [or_comm]
  rw [hs]
  apply H.connected_induce_union hc.preconnected
    (SimpleGraph.Preconnected.of_subsingleton) (v := y) (w := x)
  · exact hy
  · simp
  · exact ha.symm

lemma walk_in {T : Finset V} (h : ∀ x ∈ T, ∀ y, H.Adj x y → y ∈ T)
    {x y : V} (p : H.Walk x y) (hx : x ∈ T) : y ∈ T := by
  induction p with
  | nil => exact hx
  | cons ha p ih => exact ih (h _ hx _ ha)

lemma grow_bound {S T A : Finset V} (hs : S ⊆ T)
    (ha : A ⊆ hood H T) (hd : Disjoint A (hood H S)) :
    (hood H S).card + A.card ≤ (hood H T).card := by
  have h := card_le_card (union_subset (hood_mono H hs) ha)
  rw [card_union_of_disjoint hd.symm] at h
  exact h

set_option maxHeartbeats 2000000 in
lemma dom (hc : H.Connected) (hdeg : ∀ v, 4 ≤ (H.neighborSet v).ncard) :
    ∃ S : Finset V, (H.induce (S : Set V)).Connected ∧
      hood H S = univ ∧ Fintype.card V ≤ 4 * (univ \ S).card := by
  classical
  let N (v : V) := (H.neighborSet v).toFinset
  have nmem (v w : V) : w ∈ N v ↔ H.Adj v w := by simp [N]
  have nc (v : V) : 4 ≤ (N v).card := by
    change 4 ≤ (H.neighborSet v).toFinset.card
    rw [← Set.ncard_eq_toFinset_card']
    exact hdeg v
  let good (S : Finset V) := (H.induce (S : Set V)).Connected ∧
        2 * S.card ≤ (hood H S).card + 2 * (dead H S).card
  obtain ⟨v⟩ := hc.nonempty
  have init : good {v} := by
    refine ⟨?_, ?_⟩
    · rw [coe_singleton]
      exact SimpleGraph.Connected.of_subsingleton
    · have h : N v ⊆ hood H {v} := by
        intro w hw
        exact (mem_hood H).2 (Or.inr ⟨v, by simp, ((nmem v w).1 hw).symm⟩)
      have := card_le_card h
      have := nc v
      simp only [card_singleton]
      omega
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.powerset.filter good) card
    ⟨{v}, by simp [init]⟩
  have hg : good S := (mem_filter.1 hS).2
  have maximal (T : Finset V) (ht : good T) : T.card ≤ S.card :=
    hmax T (by simp [ht])
  let T := hood H S
  have sT : S ⊆ T := sub_hood H S
  let out (x : V) := N x \ T
  have omem (x y : V) : y ∈ out x ↔ H.Adj x y ∧ y ∉ T := by simp [out, nmem]
  have grow (x : V) (hx : x ∈ T) (hxS : x ∉ S)
      (hl : (out x).Nonempty) :
      dead H S ⊆ dead H (insert x S) := by
    apply dead_mono H (subset_insert _ _)
    intro z hz
    have hz' := (mem_dead H).1 hz
    obtain ⟨w, hw⟩ := hl
    have hwo := (omem x w).1 hw
    have hn : z ≠ x := by
      rintro rfl
      exact hwo.2 (hz'.2 w hwo.1)
    simp [hn, hz'.1.2]
  have expand (x : V) (hx : x ∈ T) :
      out x ⊆ hood H (insert x S) := by
    intro y hy
    exact (mem_hood H).2 (Or.inr ⟨x, by simp, ((omem x y).1 hy).1.symm⟩)
  have disj (x : V) : Disjoint (out x) T := sdiff_disjoint
  have small (x : V) (hx : x ∈ T) (hxS : x ∉ S) : (out x).card ≤ 1 := by
    by_contra! hk
    have hinc := grow_bound H (subset_insert x S) (expand x hx) (disj x)
    have hd := card_le_card (grow x hx hxS (card_pos.1 (by omega)))
    have hi := card_insert_of_notMem hxS
    have h := hg.2
    have hm := maximal (insert x S) ⟨conn_insert H hg.1 hx, by
      change T.card + (out x).card ≤ _ at hinc
      change 2 * S.card ≤ T.card + _ at h
      omega⟩
    omega
  have full : T = univ := by
    by_contra hne
    have hex : ∃ y, y ∉ T := by
      by_contra! hh
      exact hne (eq_univ_of_forall hh)
    obtain ⟨b, hb⟩ := hex
    obtain ⟨a, ha⟩ := hg.1.nonempty
    have haT : a ∈ T := sT ha
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ T, ∃ y ∉ T, H.Adj x y := by
      by_contra! h
      obtain ⟨p⟩ := hc a b
      exact hb (walk_in H (fun u hu w hw => by
        by_contra hn
        exact h u hu w hn hw) p haT)
    have hxS : x ∉ S := fun hs => hy ((mem_hood H).2 (Or.inr ⟨x, hs, hxy.symm⟩))
    have hyo : y ∈ out x := (omem x y).2 ⟨hxy, hy⟩
    have hl : (out x).Nonempty := ⟨y, hyo⟩
    have hyS : y ∉ insert x S := by
      intro hh
      rcases mem_insert.1 hh with rfl | hh
      · exact hy hx
      · exact hy (sT hh)
    have hyT' : y ∈ hood H (insert x S) := expand x hx hyo
    by_cases hk : 3 ≤ (out y).card
    · let U := insert y (insert x S)
      have hSU : S ⊆ U := fun z hz => by simp [U, hz]
      have hA : insert y (out y) ⊆ hood H U := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact sub_hood H U (by simp [U])
        · exact (mem_hood H).2 (Or.inr ⟨y, by simp [U], ((omem y z).1 hz).1.symm⟩)
      have hdis : Disjoint (insert y (out y)) T := by
        rw [disjoint_insert_left]
        exact ⟨hy, disj y⟩
      have hn : y ∉ out y := by simp [omem]
      have hi := grow_bound H hSU hA hdis
      rw [card_insert_of_notMem hn] at hi
      have hd := card_le_card (dead_mono H hSU (by
        intro z hz
        have hz' := (mem_dead H).1 hz
        have hzx : z ≠ x := by
          rintro rfl
          exact hy (hz'.2 y hxy)
        have hzy : z ≠ y := fun e => hy (e ▸ hz'.1.1)
        simp [U, hzx, hzy, hz'.1.2]))
      have hcard : U.card = S.card + 2 := by simp [U, card_insert_of_notMem, hyS, hxS]
      have hm := maximal U ⟨conn_insert H (conn_insert H hg.1 hx) hyT', by
        rw [hcard]
        have h := hg.2
        change 2 * S.card ≤ T.card + _ at h
        change T.card + _ ≤ _ at hi
        omega⟩
      omega
    · obtain ⟨z, hzT, hzy, hzx⟩ : ∃ z ∈ T, H.Adj y z ∧ z ≠ x := by
        by_contra! hh
        have hsub : N y ⊆ insert x (out y) := by
          intro z hz
          by_cases hzT : z ∈ T
          · exact mem_insert.2 (Or.inl (hh z hzT ((nmem y z).1 hz)))
          · exact mem_insert.2 (Or.inr ((omem y z).2 ⟨(nmem y z).1 hz, hzT⟩))
        have := card_le_card hsub
        have := card_insert_le x (out y)
        have := nc y
        omega
      have hzS : z ∉ S := fun hs => hy ((mem_hood H).2 (Or.inr ⟨z, hs, hzy⟩))
      have hzd : z ∉ dead H S := fun hd => hy ((mem_dead H).1 hd |>.2 y hzy.symm)
      have hzd' : z ∈ dead H (insert x S) := by
        apply (mem_dead H).2
        refine ⟨⟨hood_mono H (subset_insert x S) hzT, by simp [hzx, hzS]⟩, ?_⟩
        intro w hw
        by_cases hwT : w ∈ T
        · exact hood_mono H (subset_insert x S) hwT
        · have hsame := card_le_one_iff.1 (small z hzT hzS)
              ((omem z w).2 ⟨hw, hwT⟩) ((omem z y).2 ⟨hzy.symm, hy⟩)
          rwa [hsame]
      have hdsub : insert z (dead H S) ⊆ dead H (insert x S) :=
        insert_subset hzd' (grow x hx hxS hl)
      have hd := card_le_card hdsub
      rw [card_insert_of_notMem hzd] at hd
      have hi := card_le_card (hood_mono H (subset_insert x S))
      have hcard := card_insert_of_notMem hxS
      have hm := maximal (insert x S) ⟨conn_insert H hg.1 hx, by
        rw [hcard]
        have h := hg.2
        omega⟩
      omega
  refine ⟨S, hg.1, full, ?_⟩
  have hd : dead H S ⊆ univ \ S := by
    intro x hx
    simp [(mem_dead H).1 hx |>.1.2]
  have hdcard := card_le_card hd
  have hc' := card_sdiff_add_card_eq_card (subset_univ S)
  have hh := hg.2
  rw [show hood H S = univ from full, card_univ] at hh
  rw [card_univ] at hc'
  omega

lemma extend_conn {S U : Finset V} (hc : (H.induce (S : Set V)).Connected)
    (hdom : hood H S = univ) (hs : S ⊆ U) :
    (H.induce (U : Set V)).Connected := by
  classical
  obtain ⟨v, hv⟩ := hc.nonempty
  apply H.induce_connected_of_patches v (hs hv)
  intro w hw
  have hw' : w ∈ hood H S := by simp [hdom]
  have h := conn_insert H hc hw'
  refine ⟨(insert w S : Finset V), ?_, ?_, ?_, ?_⟩
  · exact fun z hz => insert_subset hw hs hz
  · simp [hv]
  · simp
  · exact h _ _

end OMA.P_mo_370527

open OMA.P_mo_370527

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_370527.main := by
  classical
  intro V _ G H hc hGH hg hh
  obtain ⟨S, hS, hdom, hcard⟩ := dom H (hc.mono hGH) hh
  let L : Finset V := univ \ S
  let good (I : Finset V) := I ⊆ L ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  obtain ⟨I, hi, hmax⟩ := exists_max_image (L.powerset.filter good) card
    ⟨∅, by simp [good]⟩
  have hi' := (mem_filter.1 hi).2
  have cover : ∀ x ∈ L \ I, ∃ y ∈ I, G.Adj x y := by
    intro x hx
    obtain ⟨hxL, hxI⟩ := mem_sdiff.1 hx
    by_contra! hn
    have hgood : good (insert x I) := by
      refine ⟨insert_subset hxL hi'.1, ?_⟩
      intro a ha b hb
      rcases mem_insert.1 ha with ha | ha
      · subst a
        rcases mem_insert.1 hb with hb | hb
        · subst b; exact G.irrefl
        · exact hn _ hb
      · rcases mem_insert.1 hb with hb | hb
        · subst b; exact fun h => hn _ ha h.symm
        · exact hi'.2 _ ha _ hb
    have hm := hmax (insert x I) (by simp [hgood, hgood.1])
    rw [card_insert_of_notMem hxI] at hm
    omega
  have cut (A : Finset V) (ha : A ⊆ L)
      (hcross : ∀ x ∈ A, ∃ y ∉ A, G.Adj x y) (hsize : L.card ≤ 2 * A.card) :
      ∃ U : Finset V, (H.induce (U : Set V)).Connected ∧
        Fintype.card V ≤ 16 * (boundary G U).card := by
    let U : Finset V := univ \ A
    have hSU : S ⊆ U := by
      intro x hx
      simp only [U, mem_sdiff, mem_univ, true_and]
      intro hxA
      exact (mem_sdiff.1 (ha hxA)).2 hx
    refine ⟨U, extend_conn H hS hdom hSU, ?_⟩
    have hsub : A ⊆ boundary G U := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hcross x hx
      simp [boundary, U, hx, hy, hxy]
      exact ⟨y, hy, hxy⟩
    have := card_le_card hsub
    change Fintype.card V ≤ 4 * L.card at hcard
    omega
  by_cases hs : L.card ≤ 2 * I.card
  · apply cut I hi'.1 _ hs
    intro x hx
    have hn : (G.neighborSet x).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      have := hg x
      omega
    obtain ⟨y, hy⟩ := hn
    exact ⟨y, fun hyI => hi'.2 x hx y hyI hy, hy⟩
  · apply cut (L \ I) sdiff_subset _ (by
      have := card_sdiff_add_card_eq_card hi'.1
      omega)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := cover x hx
    exact ⟨y, fun h => (mem_sdiff.1 h).2 hy, hxy⟩
