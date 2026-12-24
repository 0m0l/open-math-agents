import OMAReductions.R_Erdos642_erdos_642_R1_H1_R1_H1_R1

/-! Bounded column count: four rows with the same four columns would give an eight-cycle
with eight chords, so each column set is used at most three times. -/

open scoped Classical

namespace OMA.E642H1

open SimpleGraph

theorem adj_of {V : Type} {R : Finset V} {F : V → Finset V} {x t : V} (hx : x ∈ R) (ht : t ∈ F x)
    (hne : x ≠ t) : (SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)).Adj x t := by
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨hx, ht⟩⟩

theorem eight_cycle {V : Type} [Fintype V] (R : Finset V) (F : V → Finset V)
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords
      (SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)))
    (x1 x2 x3 x4 a b c e : V)
    (r1 : x1 ∈ R) (r2 : x2 ∈ R) (r3 : x3 ∈ R) (r4 : x4 ∈ R)
    (m1 : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → t ∈ F x1)
    (m2 : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → t ∈ F x2)
    (m3 : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → t ∈ F x3)
    (m4 : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → t ∈ F x4)
    
    (h_x1_x2 : x1 ≠ x2) (h_x1_x3 : x1 ≠ x3) (h_x1_x4 : x1 ≠ x4) (h_x1_a : x1 ≠ a)
    (h_x1_b : x1 ≠ b) (h_x1_c : x1 ≠ c) (h_x1_e : x1 ≠ e) (h_x2_x1 : x2 ≠ x1)
    (h_x2_x3 : x2 ≠ x3) (h_x2_x4 : x2 ≠ x4) (h_x2_a : x2 ≠ a) (h_x2_b : x2 ≠ b)
    (h_x2_c : x2 ≠ c) (h_x2_e : x2 ≠ e) (h_x3_x1 : x3 ≠ x1) (h_x3_x2 : x3 ≠ x2)
    (h_x3_x4 : x3 ≠ x4) (h_x3_a : x3 ≠ a) (h_x3_b : x3 ≠ b) (h_x3_c : x3 ≠ c)
    (h_x3_e : x3 ≠ e) (h_x4_x1 : x4 ≠ x1) (h_x4_x2 : x4 ≠ x2) (h_x4_x3 : x4 ≠ x3)
    (h_x4_a : x4 ≠ a) (h_x4_b : x4 ≠ b) (h_x4_c : x4 ≠ c) (h_x4_e : x4 ≠ e)
    (h_a_x1 : a ≠ x1) (h_a_x2 : a ≠ x2) (h_a_x3 : a ≠ x3) (h_a_x4 : a ≠ x4)
    (h_a_b : a ≠ b) (h_a_c : a ≠ c) (h_a_e : a ≠ e) (h_b_x1 : b ≠ x1)
    (h_b_x2 : b ≠ x2) (h_b_x3 : b ≠ x3) (h_b_x4 : b ≠ x4) (h_b_a : b ≠ a)
    (h_b_c : b ≠ c) (h_b_e : b ≠ e) (h_c_x1 : c ≠ x1) (h_c_x2 : c ≠ x2)
    (h_c_x3 : c ≠ x3) (h_c_x4 : c ≠ x4) (h_c_a : c ≠ a) (h_c_b : c ≠ b)
    (h_c_e : c ≠ e) (h_e_x1 : e ≠ x1) (h_e_x2 : e ≠ x2) (h_e_x3 : e ≠ x3)
    (h_e_x4 : e ≠ x4) (h_e_a : e ≠ a) (h_e_b : e ≠ b) (h_e_c : e ≠ c) : False := by
  let G := SimpleGraph.fromRel (fun x y => x ∈ R ∧ y ∈ F x)
  have A1a : G.Adj x1 a := adj_of r1 (m1 a (by simp)) h_x1_a
  have A1b : G.Adj x1 b := adj_of r1 (m1 b (by simp)) h_x1_b
  have A1c : G.Adj x1 c := adj_of r1 (m1 c (by simp)) h_x1_c
  have A1e : G.Adj x1 e := adj_of r1 (m1 e (by simp)) h_x1_e
  have A2a : G.Adj x2 a := adj_of r2 (m2 a (by simp)) h_x2_a
  have A2b : G.Adj x2 b := adj_of r2 (m2 b (by simp)) h_x2_b
  have A2c : G.Adj x2 c := adj_of r2 (m2 c (by simp)) h_x2_c
  have A2e : G.Adj x2 e := adj_of r2 (m2 e (by simp)) h_x2_e
  have A3a : G.Adj x3 a := adj_of r3 (m3 a (by simp)) h_x3_a
  have A3b : G.Adj x3 b := adj_of r3 (m3 b (by simp)) h_x3_b
  have A3c : G.Adj x3 c := adj_of r3 (m3 c (by simp)) h_x3_c
  have A3e : G.Adj x3 e := adj_of r3 (m3 e (by simp)) h_x3_e
  have A4a : G.Adj x4 a := adj_of r4 (m4 a (by simp)) h_x4_a
  have A4b : G.Adj x4 b := adj_of r4 (m4 b (by simp)) h_x4_b
  have A4c : G.Adj x4 c := adj_of r4 (m4 c (by simp)) h_x4_c
  have A4e : G.Adj x4 e := adj_of r4 (m4 e (by simp)) h_x4_e
  let w : G.Walk x1 x1 :=
    Walk.cons A1a (Walk.cons A2a.symm (Walk.cons A2b (Walk.cons A3b.symm
      (Walk.cons A3c (Walk.cons A4c.symm (Walk.cons A4e (Walk.cons A1e.symm Walk.nil)))))))
  have hcyc : w.IsCycle := by
    simp only [w, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.isPath_iff_nil,
      Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, Sym2.eq_iff, h_x1_x2, h_x1_x3, h_x1_x4, h_x1_a, h_x1_b, h_x1_c, h_x1_e, h_x2_x1, h_x2_x3, h_x2_x4, h_x2_a, h_x2_b, h_x2_c, h_x2_e, h_x3_x1, h_x3_x2, h_x3_x4, h_x3_a, h_x3_b, h_x3_c, h_x3_e, h_x4_x1, h_x4_x2, h_x4_x3, h_x4_a, h_x4_b, h_x4_c, h_x4_e, h_a_x1, h_a_x2, h_a_x3, h_a_x4, h_a_b, h_a_c, h_a_e, h_b_x1, h_b_x2, h_b_x3, h_b_x4, h_b_a, h_b_c, h_b_e, h_c_x1, h_c_x2, h_c_x3, h_c_x4, h_c_a, h_c_b, h_c_e, h_e_x1, h_e_x2, h_e_x3, h_e_x4, h_e_a, h_e_b, h_e_c]
    simp
  have hlen : w.length = 8 := rfl
  have hch := hG x1 w hcyc
  rw [hlen] at hch
  let Ch : Finset (Sym2 V) := {s(x1, b), s(x1, c), s(x2, c), s(x2, e), s(x3, e), s(x3, a),
    s(x4, a), s(x4, b)}
  have hcard : Ch.card = 8 := by
    simp only [Ch]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, h_x1_x2, h_x1_x3, h_x1_x4, h_x1_a, h_x1_b, h_x1_c, h_x1_e, h_x2_x1, h_x2_x3, h_x2_x4, h_x2_a, h_x2_b, h_x2_c, h_x2_e, h_x3_x1, h_x3_x2, h_x3_x4, h_x3_a, h_x3_b, h_x3_c, h_x3_e, h_x4_x1, h_x4_x2, h_x4_x3, h_x4_a, h_x4_b, h_x4_c, h_x4_e, h_a_x1, h_a_x2, h_a_x3, h_a_x4, h_a_b, h_a_c, h_a_e, h_b_x1, h_b_x2, h_b_x3, h_b_x4, h_b_a, h_b_c, h_b_e, h_c_x1, h_c_x2, h_c_x3, h_c_x4, h_c_a, h_c_b, h_c_e, h_e_x1, h_e_x2, h_e_x3, h_e_x4, h_e_a, h_e_b, h_e_c]
    all_goals simp
  have hsub : (Ch : Set (Sym2 V)) ⊆ {z : Sym2 V | w.IsChord z} := by
    intro z hz
    simp only [Ch, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    simp only [Set.mem_setOf_eq]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [Walk.isChord_sym2Mk]
      refine ⟨by assumption, ?_, ?_, ?_⟩
      all_goals simp only [w, Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, Sym2.eq_iff, h_x1_x2, h_x1_x3, h_x1_x4, h_x1_a, h_x1_b, h_x1_c, h_x1_e, h_x2_x1, h_x2_x3, h_x2_x4, h_x2_a, h_x2_b, h_x2_c, h_x2_e, h_x3_x1, h_x3_x2, h_x3_x4, h_x3_a, h_x3_b, h_x3_c, h_x3_e, h_x4_x1, h_x4_x2, h_x4_x3, h_x4_a, h_x4_b, h_x4_c, h_x4_e, h_a_x1, h_a_x2, h_a_x3, h_a_x4, h_a_b, h_a_c, h_a_e, h_b_x1, h_b_x2, h_b_x3, h_b_x4, h_b_a, h_b_c, h_b_e, h_c_x1, h_c_x2, h_c_x3, h_c_x4, h_c_a, h_c_b, h_c_e, h_e_x1, h_e_x2, h_e_x3, h_e_x4, h_e_a, h_e_b, h_e_c]
      all_goals simp
  have hle : Ch.card ≤ {z : Sym2 V | w.IsChord z}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

theorem four_distinct {V : Type} (s : Finset V) (h : 4 ≤ s.card) :
    ∃ a b c e : V, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s ∧ a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e := by
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, t', hat, rfl, ht'⟩ := Finset.card_eq_succ.mp htc
  obtain ⟨b, c, e, hbc, hbe, hce, rfl⟩ := Finset.card_eq_three.mp ht'
  refine ⟨a, b, c, e, hts (by simp), hts (by simp), hts (by simp), hts (by simp), ?_, ?_, ?_,
    hbc, hbe, hce⟩
  all_goals
    rintro rfl
    simp at hat

end OMA.E642H1

open OMA.E642H1 in
theorem OMA.solution : OMA.R_Erdos642_erdos_642_R1_H1_R1_H1_R1.H1 := by
  intro K d
  refine ⟨3 * 2 ^ K, ?_⟩
  intro V _ R T F hdisj hF hG _ _ hK
  have hfib : ∀ S ∈ R.image F, (R.filter (fun x => F x = S)).card ≤ 3 := by
    intro S _
    by_contra hcon
    obtain ⟨x1, x2, x3, x4, h1, h2, h3, h4, dx1x2, dx1x3, dx1x4, dx2x3, dx2x4, dx3x4⟩ :=
      four_distinct (R.filter (fun x => F x = S)) (by omega)
    simp only [Finset.mem_filter] at h1 h2 h3 h4
    have hS : S.card = 4 := h1.2 ▸ (hF x1 h1.1).2
    have hST : S ⊆ T := h1.2 ▸ (hF x1 h1.1).1
    obtain ⟨a, b, c, e, ha, hb, hc, he, dab, dac, dae, dbc, dbe, dce⟩ := four_distinct S (by omega)
    have nx : ∀ x ∈ R, ∀ t ∈ S, x ≠ t := fun x hx t ht h =>
      Finset.disjoint_left.mp hdisj hx (h ▸ hST ht)
    have mem : ∀ x, x ∈ R ∧ F x = S → ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → t ∈ F x := by
      rintro x ⟨_, hx⟩ t (rfl | rfl | rfl | rfl) <;> rw [hx] <;> assumption
    exact eight_cycle R F hG x1 x2 x3 x4 a b c e h1.1 h2.1 h3.1 h4.1 (mem x1 h1) (mem x2 h2)
      (mem x3 h3) (mem x4 h4)
      dx1x2 dx1x3 dx1x4 (nx x1 h1.1 a ha)
      (nx x1 h1.1 b hb) (nx x1 h1.1 c hc) (nx x1 h1.1 e he) (Ne.symm dx1x2)
      dx2x3 dx2x4 (nx x2 h2.1 a ha) (nx x2 h2.1 b hb)
      (nx x2 h2.1 c hc) (nx x2 h2.1 e he) (Ne.symm dx1x3) (Ne.symm dx2x3)
      dx3x4 (nx x3 h3.1 a ha) (nx x3 h3.1 b hb) (nx x3 h3.1 c hc)
      (nx x3 h3.1 e he) (Ne.symm dx1x4) (Ne.symm dx2x4) (Ne.symm dx3x4)
      (nx x4 h4.1 a ha) (nx x4 h4.1 b hb) (nx x4 h4.1 c hc) (nx x4 h4.1 e he)
      (Ne.symm (nx x1 h1.1 a ha)) (Ne.symm (nx x2 h2.1 a ha)) (Ne.symm (nx x3 h3.1 a ha)) (Ne.symm (nx x4 h4.1 a ha))
      dab dac dae (Ne.symm (nx x1 h1.1 b hb))
      (Ne.symm (nx x2 h2.1 b hb)) (Ne.symm (nx x3 h3.1 b hb)) (Ne.symm (nx x4 h4.1 b hb)) (Ne.symm dab)
      dbc dbe (Ne.symm (nx x1 h1.1 c hc)) (Ne.symm (nx x2 h2.1 c hc))
      (Ne.symm (nx x3 h3.1 c hc)) (Ne.symm (nx x4 h4.1 c hc)) (Ne.symm dac) (Ne.symm dbc)
      dce (Ne.symm (nx x1 h1.1 e he)) (Ne.symm (nx x2 h2.1 e he)) (Ne.symm (nx x3 h3.1 e he))
      (Ne.symm (nx x4 h4.1 e he)) (Ne.symm dae) (Ne.symm dbe) (Ne.symm dce)
  have hc1 : R.card ≤ 3 * (R.image F).card := Finset.card_le_mul_card_image R 3 hfib
  have hc2 : (R.image F).card ≤ 2 ^ K := by
    calc (R.image F).card ≤ T.powerset.card := by
          apply Finset.card_le_card
          intro S hS
          simp only [Finset.mem_image] at hS
          obtain ⟨x, hx, rfl⟩ := hS
          exact Finset.mem_powerset.mpr (hF x hx).1
      _ = 2 ^ T.card := Finset.card_powerset T
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK.le
  rcases Nat.eq_zero_or_pos T.card with hT | hT
  · have hR : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hT0 : T = ∅ := Finset.card_eq_zero.mp hT
      have h1 := (hF x hx).1
      have h0 := (hF x hx).2
      rw [hT0, Finset.subset_empty] at h1
      rw [h1] at h0
      simp at h0
    simp [hR]
  · calc R.card ≤ 3 * 2 ^ K * 1 := by omega
      _ ≤ 3 * 2 ^ K * T.card := Nat.mul_le_mul_left _ hT

