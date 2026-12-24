import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2: any 3-uniform linear hypergraph on Fin 21 with at most 3 degree-10
vertices and a 5-matching admits a 5-matching covering all degree-10 vertices.
-/

open Finset
open scoped Classical

-- Section 4: exists_m5_cover_D10_n21_64, close_sts21 (|K|=70), and sts21_completion_of_card_69 (|K|=69)

private lemma deg_le_10_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 21) : (K.filter fun A => v ∈ A).card ≤ 10 := by
  let Kv := K.filter fun A => v ∈ A
  have hpw : (Kv : Set (Finset (Fin 21))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hne; show Disjoint (A.erase v) (B.erase v); rw [disjoint_left]
    intro w hwA hwB
    have hsub : ({v, w} : Finset (Fin 21)) ⊆ A ∩ B := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
      · exact mem_inter.mpr ⟨mem_of_mem_erase hwA, mem_of_mem_erase hwB⟩
    have h2 := card_le_card hsub; rw [card_pair (ne_of_mem_erase hwA).symm] at h2
    have h1 := linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne; omega
  have hsub : Kv.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin 21)).erase v := by
    intro w hw; obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨ne_of_mem_erase hwA, mem_univ w⟩
  have hcard : (Kv.biUnion fun A => A.erase v).card = 2 * Kv.card := by
    rw [card_biUnion hpw]
    have h2 : ∀ A ∈ Kv, (A.erase v).card = 2 := fun A hA => by
      rw [card_erase_of_mem (mem_filter.mp hA).2, unif A (mem_filter.mp hA).1]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hle := card_le_card hsub
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hcard] at hle
  dsimp only [Kv] at hle; omega

private lemma exists_m5_cover_D10_n21_64 {K₁ : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K₁, A.card = 3)
    (linear : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1)
    (hD10 : ((univ : Finset (Fin 21)).filter fun v => (K₁.filter fun A => v ∈ A).card = 10).card ≤ 3)
    (hM5 : ∃ M : Finset (Finset (Fin 21)), M ⊆ K₁ ∧ M.card = 5 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    ∃ M : Finset (Finset (Fin 21)), M ⊆ K₁ ∧ M.card = 5 ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      ((univ : Finset (Fin 21)).filter fun v => (K₁.filter fun A => v ∈ A).card = 10) ⊆ M.biUnion id := by
  let D10 : Finset (Fin 21) := univ.filter fun v => (K₁.filter fun A => v ∈ A).card = 10
  let Good : Finset (Finset (Finset (Fin 21))) := K₁.powerset.filter fun M =>
    M.card = 5 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B
  have hGood_ne : Good.Nonempty := by
    obtain ⟨M, hMsub, hMc, hMd⟩ := hM5
    exact ⟨M, mem_filter.mpr ⟨mem_powerset.mpr hMsub, hMc, hMd⟩⟩
  obtain ⟨M, hMgood, hMmax⟩ := exists_max_image Good (fun M => (M.biUnion id ∩ D10).card) hGood_ne
  have hMsub : M ⊆ K₁ := mem_powerset.mp (mem_filter.mp hMgood).1
  have hMc : M.card = 5 := (mem_filter.mp hMgood).2.1
  have hMd : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (mem_filter.mp hMgood).2.2
  refine ⟨M, hMsub, hMc, hMd, ?_⟩
  by_contra hnot_sub
  rw [subset_iff] at hnot_sub; push Not at hnot_sub
  obtain ⟨v, hvD10, hvNotM⟩ := hnot_sub
  have hv_deg10 : (K₁.filter fun A => v ∈ A).card = 10 := (mem_filter.mp hvD10).2
  let VM : Finset (Fin 21) := M.biUnion id
  have hVM_card : VM.card = 15 := by
    dsimp only [VM]
    have hpw : (M : Set (Finset (Fin 21))).PairwiseDisjoint id := fun X hX Y hY hne => hMd X hX Y hY hne
    rw [card_biUnion hpw]
    dsimp only [id]
    rw [sum_congr rfl fun X hX => unif X (hMsub hX), sum_const, smul_eq_mul, hMc]
  have hD10_in_le2 : (VM ∩ D10).card ≤ 2 := by
    have hsub : insert v (VM ∩ D10) ⊆ D10 := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact hvD10
      · exact (mem_inter.mp hx').2
    have hnot : v ∉ VM ∩ D10 := fun h => hvNotM (mem_inter.mp h).1
    have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle
    have hD10_le : D10.card ≤ 3 := hD10; omega
  -- Helper: swapping E ∈ M out and A ∈ K₁ (with v ∈ A) in if A is disjoint from M.erase E and (E.erase w) avoids D10
  have swap_contra : ∀ E ∈ M, ∀ A ∈ K₁, v ∈ A →
      (∀ B ∈ M, B ≠ E → Disjoint A B) →
      (∀ d ∈ D10, d ∈ E → d ∈ A) → False := by
    intro E hEM A hAK hvA hAdisj hkeep
    have hA_not : A ∉ M.erase E := fun h => hvNotM (mem_biUnion.mpr ⟨A, mem_of_mem_erase h, hvA⟩)
    let M' := insert A (M.erase E)
    have hM'good : M' ∈ Good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
      · intro X hX; rcases mem_insert.mp hX with rfl | hX'; exact hAK; exact hMsub (mem_of_mem_erase hX')
      · rw [card_insert_of_notMem hA_not, card_erase_of_mem hEM, hMc]
      · intro X hX Y hY hXY
        rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
        · exact (hXY rfl).elim
        · exact hAdisj Y (mem_of_mem_erase hY') (ne_of_mem_erase hY')
        · exact (hAdisj X (mem_of_mem_erase hX') (ne_of_mem_erase hX')).symm
        · exact hMd X (mem_of_mem_erase hX') Y (mem_of_mem_erase hY') hXY
    have hinc : insert v (VM ∩ D10) ⊆ M'.biUnion id ∩ D10 := by
      intro d hd; rcases mem_insert.mp hd with rfl | hd'
      · exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨A, mem_insert_self .., hvA⟩, hvD10⟩
      · obtain ⟨hdM, hdD⟩ := mem_inter.mp hd'
        obtain ⟨B, hBM, hdB⟩ := mem_biUnion.mp hdM
        refine mem_inter.mpr ⟨?_, hdD⟩
        by_cases hBE : B = E
        · subst hBE; exact mem_biUnion.mpr ⟨A, mem_insert_self .., hkeep d hdD hdB⟩
        · exact mem_biUnion.mpr ⟨B, mem_insert_of_mem (mem_erase.mpr ⟨hBE, hBM⟩), hdB⟩
    have hnot : v ∉ VM ∩ D10 := fun h => hvNotM (mem_inter.mp h).1
    have hle1 := card_le_card hinc
    rw [card_insert_of_notMem hnot] at hle1
    have hle2 : (M'.biUnion id ∩ D10).card ≤ (VM ∩ D10).card := hMmax M' hM'good
    omega
  -- Partition univ.erase v via Kv := K₁.filter (v ∈ ·)
  let Kv := K₁.filter fun A => v ∈ A
  have hpw_v : (Kv : Set (Finset (Fin 21))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hne; show Disjoint (A.erase v) (B.erase v); rw [disjoint_left]
    intro w hwA hwB
    have hsub : ({v, w} : Finset (Fin 21)) ⊆ A ∩ B := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
      · exact mem_inter.mpr ⟨mem_of_mem_erase hwA, mem_of_mem_erase hwB⟩
    have h2 := card_le_card hsub; rw [card_pair (ne_of_mem_erase hwA).symm] at h2
    have h1 := linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne; omega
  have hbiu_v : Kv.biUnion (fun A => A.erase v) = (univ : Finset (Fin 21)).erase v := by
    apply eq_of_subset_of_card_le
    · intro w hw; obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨ne_of_mem_erase hwA, mem_univ w⟩
    · rw [card_biUnion hpw_v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      have h2 : ∀ A ∈ Kv, (A.erase v).card = 2 := fun A hA => by
        rw [card_erase_of_mem (mem_filter.mp hA).2, unif A (mem_filter.mp hA).1]
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, hv_deg10]
  -- Case 1: some A ∈ Kv is disjoint from VM -> swap with any E ∈ M disjoint from D10!
  by_cases h0 : ∃ A ∈ Kv, (A ∩ VM).card = 0
  · obtain ⟨A, hAKv, hA0⟩ := h0
    have hMhit_le2 : (M.filter fun E => (E ∩ D10).Nonempty).card ≤ 2 := by
      let f : Finset (Fin 21) → Fin 21 := fun E =>
        if h : (E ∩ D10).Nonempty then Classical.choose h else v
      have hsub : (M.filter fun E => (E ∩ D10).Nonempty).image f ⊆ VM ∩ D10 := by
        intro d hd; obtain ⟨E, hE, rfl⟩ := mem_image.mp hd
        have hne := (mem_filter.mp hE).2
        simp only [f, dif_pos hne]
        have hsp := Classical.choose_spec hne
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨E, (mem_filter.mp hE).1, (mem_inter.mp hsp).1⟩, (mem_inter.mp hsp).2⟩
      have hinj : Set.InjOn f ((M.filter fun E => (E ∩ D10).Nonempty) : Set _) := by
        intro E1 h1 E2 h2 heq; by_contra hne
        have hne1 := (mem_filter.mp h1).2; have hne2 := (mem_filter.mp h2).2
        simp only [f, dif_pos hne1, dif_pos hne2] at heq
        exact disjoint_left.mp (hMd E1 (mem_filter.mp h1).1 E2 (mem_filter.mp h2).1 hne)
          (mem_inter.mp (Classical.choose_spec hne1)).1 (heq ▸ (mem_inter.mp (Classical.choose_spec hne2)).1)
      calc (M.filter fun E => (E ∩ D10).Nonempty).card
          = ((M.filter fun E => (E ∩ D10).Nonempty).image f).card := (card_image_of_injOn hinj).symm
        _ ≤ (VM ∩ D10).card := card_le_card hsub
        _ ≤ 2 := hD10_in_le2
    have hfree : (M.filter fun E => ¬ (E ∩ D10).Nonempty).Nonempty := by
      have hU : (M.filter fun E => (E ∩ D10).Nonempty) ∪ (M.filter fun E => ¬ (E ∩ D10).Nonempty) = M := by
        ext E; simp only [mem_union, mem_filter]; by_cases h : (E ∩ D10).Nonempty <;> simp [h]
      have hd : Disjoint (M.filter fun E => (E ∩ D10).Nonempty) (M.filter fun E => ¬ (E ∩ D10).Nonempty) :=
        disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hsum := card_union_of_disjoint hd; rw [hU, hMc] at hsum
      rw [← card_pos]; omega
    obtain ⟨E, hE⟩ := hfree
    have hA_disj_VM : Disjoint A VM := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hA0)
    exact swap_contra E (mem_filter.mp hE).1 A (mem_filter.mp hAKv).1 (mem_filter.mp hAKv).2
      (fun B hBM _ => disjoint_left.mpr fun x hxA hxB => disjoint_left.mp hA_disj_VM hxA (mem_biUnion.mpr ⟨B, hBM, hxB⟩))
      (fun d hdD hdE => ((mem_filter.mp hE).2 ⟨d, mem_inter.mpr ⟨hdE, hdD⟩⟩).elim)
  -- Case 2: Every A ∈ Kv has |A ∩ VM| ∈ {1, 2}, forcing |Kv1| = 5!
  · push Not at h0
    let Kv1 := Kv.filter fun A => (A ∩ VM).card = 1
    let Kv2 := Kv.filter fun A => (A ∩ VM).card = 2
    have hcard_le2 : ∀ A ∈ Kv, (A ∩ VM).card = 1 ∨ (A ∩ VM).card = 2 := by
      intro A hA
      have hsub : A ∩ VM ⊆ A.erase v := fun x hx =>
        mem_erase.mpr ⟨fun h => hvNotM (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mp hA).2, unif A (mem_filter.mp hA).1] at hle
      have hne0 := h0 A hA; omega
    have hKv_split : Kv1.card + Kv2.card = 10 := by
      have hU : Kv1 ∪ Kv2 = Kv := by
        ext A; simp only [Kv1, Kv2, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases hcard_le2 A h with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
      have hd : Disjoint Kv1 Kv2 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [← card_union_of_disjoint hd, hU, hv_deg10]
    have hsum15 : ∑ A ∈ Kv, (A ∩ VM).card = 15 := by
      have hVM_sub : VM ⊆ (univ : Finset (Fin 21)).erase v := fun x hx =>
        mem_erase.mpr ⟨fun h => hvNotM (h ▸ hx), mem_univ x⟩
      have hVM_eq : VM = Kv.biUnion (fun A => A ∩ VM) := by
        ext x; simp only [mem_biUnion, mem_inter]
        constructor
        · intro hx
          have hx' : x ∈ Kv.biUnion (fun A => A.erase v) := hbiu_v.symm ▸ hVM_sub hx
          obtain ⟨A, hAKv, hxA⟩ := mem_biUnion.mp hx'
          exact ⟨A, hAKv, mem_of_mem_erase hxA, hx⟩
        · rintro ⟨_, _, _, hx⟩; exact hx
      have hpw' : (Kv : Set (Finset (Fin 21))).PairwiseDisjoint (fun A => A ∩ VM) := by
        intro A hA B hB hne; show Disjoint (A ∩ VM) (B ∩ VM); rw [disjoint_left]
        intro x hx1 hx2
        have hxv : x ≠ v := fun h => hvNotM (h ▸ (mem_inter.mp hx1).2)
        exact disjoint_left.mp (hpw_v hA hB hne)
          (mem_erase.mpr ⟨hxv, (mem_inter.mp hx1).1⟩) (mem_erase.mpr ⟨hxv, (mem_inter.mp hx2).1⟩)
      have hcard_eq : VM.card = (Kv.biUnion fun A => A ∩ VM).card := congrArg Finset.card hVM_eq
      rw [hVM_card, card_biUnion hpw'] at hcard_eq; exact hcard_eq.symm
    have hsum_split : ∑ A ∈ Kv, (A ∩ VM).card = Kv1.card + 2 * Kv2.card := by
      have hU : Kv1 ∪ Kv2 = Kv := by
        ext A; simp only [Kv1, Kv2, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases hcard_le2 A h with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
      have hd : Disjoint Kv1 Kv2 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [← hU, sum_union hd]
      have h1 : ∑ A ∈ Kv1, (A ∩ VM).card = Kv1.card := by
        rw [sum_congr rfl fun A hA => (mem_filter.mp hA).2, sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ A ∈ Kv2, (A ∩ VM).card = 2 * Kv2.card := by
        rw [sum_congr rfl fun A hA => (mem_filter.mp hA).2, sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    have hKv1_5 : Kv1.card = 5 := by omega
    -- Extract the 5 distinct vertices W1 ⊆ VM hit by Kv1
    let wOf (A : Finset (Fin 21)) : Fin 21 :=
      if h : (A ∩ VM).Nonempty then Classical.choose h else v
    have hwOf_spec : ∀ A ∈ Kv1, A ∩ VM = {wOf A} := fun A hA => by
      have h1 := (mem_filter.mp hA).2
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hne : (A ∩ VM).Nonempty := ⟨w, hw ▸ mem_singleton_self w⟩
      have hmem : wOf A ∈ A ∩ VM := by simp only [wOf, dif_pos hne]; exact Classical.choose_spec hne
      rw [hw] at hmem ⊢; rw [mem_singleton.mp hmem]
    have hwOf_inj : Set.InjOn wOf (Kv1 : Set _) := by
      intro A hA B hB heq; by_contra hne
      have hA1 := (mem_filter.mp hA).1; have hB1 := (mem_filter.mp hB).1
      have hwA : wOf A ∈ A ∩ VM := by rw [hwOf_spec A hA]; simp
      have hwB : wOf A ∈ B ∩ VM := by rw [heq, hwOf_spec B hB]; simp
      have hxv : wOf A ≠ v := fun h => hvNotM (h ▸ (mem_inter.mp hwA).2)
      exact disjoint_left.mp (hpw_v hA1 hB1 hne)
        (mem_erase.mpr ⟨hxv, (mem_inter.mp hwA).1⟩) (mem_erase.mpr ⟨hxv, (mem_inter.mp hwB).1⟩)
    -- Bad vertices: vertices in E.erase d for some d ∈ VM ∩ D10 and E ∈ M with d ∈ E (size ≤ 2 * |VM ∩ D10| ≤ 4!)
    let Bad : Finset (Fin 21) := (VM ∩ D10).biUnion fun d =>
      (M.filter fun E => d ∈ E).biUnion fun E => E.erase d
    have hBad_le4 : Bad.card ≤ 4 := by
      calc Bad.card
          ≤ ∑ d ∈ VM ∩ D10, ((M.filter fun E => d ∈ E).biUnion fun E => E.erase d).card := card_biUnion_le
        _ ≤ ∑ _d ∈ VM ∩ D10, 2 := sum_le_sum fun d hd => by
            obtain ⟨E, hEM, hdE⟩ := mem_biUnion.mp (mem_inter.mp hd).1
            dsimp only [id] at hdE
            have huniq : M.filter (fun X => d ∈ X) = {E} := by
              ext X; simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨hXM, hdX⟩; by_contra hne
                exact disjoint_left.mp (hMd X hXM E hEM hne) hdX hdE
              · rintro rfl; exact ⟨hEM, hdE⟩
            rw [huniq, singleton_biUnion, card_erase_of_mem hdE, unif E (hMsub hEM)]
        _ = 2 * (VM ∩ D10).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 := by omega
    have hex_good : (Kv1.image wOf \ Bad).Nonempty := by
      rw [← card_pos]
      have hW5 : (Kv1.image wOf).card = 5 := by rw [card_image_of_injOn hwOf_inj, hKv1_5]
      have := le_card_sdiff Bad (Kv1.image wOf); omega
    obtain ⟨w, hw⟩ := hex_good
    obtain ⟨A, hAKv1, rfl⟩ := mem_image.mp (mem_sdiff.mp hw).1
    have hwNotBad : wOf A ∉ Bad := (mem_sdiff.mp hw).2
    have hw_mem : wOf A ∈ A ∩ VM := by rw [hwOf_spec A hAKv1]; simp
    obtain ⟨E, hEM, hwE⟩ := mem_biUnion.mp (mem_inter.mp hw_mem).2
    have hAKv := (mem_filter.mp hAKv1).1
    exact swap_contra E hEM A (mem_filter.mp hAKv).1 (mem_filter.mp hAKv).2
      (fun B hBM hBE => by
        rw [disjoint_left]; intro x hxA hxB
        have hxVM : x ∈ A ∩ VM := mem_inter.mpr ⟨hxA, mem_biUnion.mpr ⟨B, hBM, hxB⟩⟩
        rw [hwOf_spec A hAKv1, mem_singleton] at hxVM
        subst hxVM
        exact disjoint_left.mp (hMd E hEM B hBM hBE.symm) hwE hxB)
      (fun d hdD hdE => by
        by_cases hdw : d = wOf A
        · subst hdw; exact (mem_inter.mp hw_mem).1
        · exfalso; apply hwNotBad
          refine mem_biUnion.mpr ⟨d, mem_inter.mpr ⟨mem_biUnion.mpr ⟨E, hEM, hdE⟩, hdD⟩, ?_⟩
          exact mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hEM, hdE⟩, mem_erase.mpr ⟨Ne.symm hdw, hwE⟩⟩)


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun _K₁ unif linear hD10 hM5 => exists_m5_cover_D10_n21_64 unif linear hD10 hM5
