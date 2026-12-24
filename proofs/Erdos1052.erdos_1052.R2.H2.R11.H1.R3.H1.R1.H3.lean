import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R3.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R11.H1.R3.H1.R1
-- Credit: @NathanNT
-- H3 := ∀ (P : Finset ℕ) (D : ℕ),     (∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q < p → q < r → q ∣ p+1 → q ∣ r+1 → p = r) →     (∀ L : List ℕ, (∀ p ∈ L, p ∈ P) →       L.IsChain (fun p q => q < p ∧ q ∣ p+1) → L.length ≤ D) →     P.card ≤ (P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p+1)).card * D

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1.H3 := by
  classical
  intro P D hparent hlen
  let edge (p q : ℕ) := q < p ∧ q ∣ p + 1
  let leaves := P.filter (fun p => ∀ q ∈ P, q < p → ¬ q ∣ p + 1)
  -- A vertex has at most one parent, so a leaf and a distance recover its ancestor.
  let up (q : ℕ) := if h : ∃ p ∈ P, edge p q then h.choose else q
  have step {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (he : edge p q) : up q = p := by
    have ex : ∃ v ∈ P, edge v q := ⟨p, hp, he⟩
    unfold up
    rw [dif_pos ex]
    obtain ⟨hv, hvq⟩ := ex.choose_spec
    exact hparent q hq _ hv p hp hvq.1 he.1 hvq.2 he.2
  have path (p : ℕ) (hp : p ∈ P) :
      ∃ (t : ℕ) (L : List ℕ), t ∈ leaves ∧ (∀ q ∈ L, q ∈ P) ∧
        (p :: L).IsChain edge ∧ up^[L.length] t = p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases children : ∃ q ∈ P, edge p q
      · obtain ⟨q, hq, he⟩ := children
        obtain ⟨t, L, ht, hm, hc, hu⟩ := ih q he.1 hq
        refine ⟨t, q :: L, ht, ?_, List.isChain_cons_cons.mpr ⟨he, hc⟩, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hq
          · exact hm v hv
        · rw [List.length_cons, Function.iterate_succ_apply', hu, step hp hq he]
      · refine ⟨p, [], Finset.mem_filter.mpr ⟨hp, ?_⟩, by simp, by simp, rfl⟩
        intro q hq lt hd
        exact children ⟨q, hq, lt, hd⟩
  have cover : P.card ≤ (leaves ×ˢ Finset.range D).card := by
    refine Finset.card_le_card_of_surjOn (fun ti : ℕ × ℕ => up^[ti.2] ti.1) ?_
    intro p hp
    obtain ⟨t, L, ht, hm, hc, hu⟩ := path p hp
    have len := hlen (p :: L) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hm q hq) hc
    exact ⟨(t, L.length), Finset.mem_product.mpr ⟨ht, Finset.mem_range.mpr len⟩, hu⟩
  rwa [Finset.card_product, Finset.card_range] at cover
