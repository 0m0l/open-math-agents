import OMAReductions.R_oeis_a262526_R1

-- Step oeis-a262526.R1.H1: hypothesis H1 of reduction oeis-a262526.R1

open OMA.S_oeis_a262526

private def pal13 : List Bool :=
  (List.range 13).map fun m => (Nat.digits 10 m).reverse == Nat.digits 10 m

private lemma pal13_eq {m : ℕ} (hm : m < 13) : pal13.getD m false = true ↔ IsPal m := by
  simp only [pal13, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hm, Option.map_some, Option.getD_some, beq_iff_eq, IsPal]

private def rFast (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun uv =>
    let u := uv.1
    let v := uv.2
    let w := n - u - v
    u ≤ v ∧ v ≤ w ∧ u + v + w = n ∧
      pal13.getD u false = true ∧ pal13.getD v false = true ∧ pal13.getD w false = true).card

private lemma rFast_eq {n : ℕ} (hn : n < 13) : rFast n = r n := by
  unfold rFast r
  apply Finset.card_bij (fun uv _ => (uv.1, uv.2, n - uv.1 - uv.2))
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv ⊢
    rcases huv with ⟨⟨hu, hv⟩, h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨hu, hv, by omega⟩, h1, h2, h3, ?_, ?_, ?_⟩
    · exact (pal13_eq (by omega)).mp h4
    · exact (pal13_eq (by omega)).mp h5
    · exact (pal13_eq (by omega)).mp h6
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
    rcases Prod.ext_iff.mp heq with ⟨rfl, heq2⟩
    rcases Prod.ext_iff.mp heq2 with ⟨rfl, _⟩
    rfl
  · intro ⟨u, v, w⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨hu, hv, _⟩, h1, h2, h3, h4, h5, h6⟩
    have hweq : w = n - u - v := by omega
    subst hweq
    refine ⟨(u, v), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hu, hv⟩, h1, h2, h3,
      (pal13_eq (by omega)).mpr h4, (pal13_eq (by omega)).mpr h5, (pal13_eq (by omega)).mpr h6⟩

private lemma checkH1_ok :
    (aData.filter (fun a => decide (a ≤ 4))).all (fun a =>
      (List.range 13).all fun k => !(decide (a < k)) || decide (rFast a < rFast k)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 := by
  intro a ha ha4 k hak hk12
  have ha_mem : a ∈ aData.filter (fun x => decide (x ≤ 4)) :=
    List.mem_filter.mpr ⟨ha, decide_eq_true ha4⟩
  have h1 := List.all_eq_true.mp checkH1_ok a ha_mem
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega))
  simp only [decide_eq_true hak, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  rw [← rFast_eq (by omega), ← rFast_eq (by omega)]
  exact h2
