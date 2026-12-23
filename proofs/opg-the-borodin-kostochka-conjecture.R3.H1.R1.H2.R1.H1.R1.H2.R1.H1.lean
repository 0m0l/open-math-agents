import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro R hR2 hR4
  letI : Fintype R := Fintype.ofFinite R
  let e := (G.induce R).edgeSet.ncard
  let n := R.ncard
  have hn : Fintype.card R = n := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have he : e ≤ n.choose 2 := by
    simpa only [e, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, hn] using
      (G.induce R).card_edgeFinset_le_card_choose_two
  have hp : 24 ≤ 18 * (n : ℤ) - 8 * (e : ℤ) := by
    have hn' : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn' with h | h | h
    · rw [h, show (2 : ℕ).choose 2 = 1 by decide] at he; omega
    · rw [h, show (3 : ℕ).choose 2 = 3 by decide] at he; omega
    · rw [h, show (4 : ℕ).choose 2 = 6 by decide] at he; omega
  refine ⟨hp, fun hEq => ?_⟩
  change 18 * (n : ℤ) - 8 * (e : ℤ) = 24 at hEq
  have hFour : n = 4 := by omega
  have hFull : e = n.choose 2 := by rw [hFour, show (4 : ℕ).choose 2 = 6 by decide]; omega
  refine ⟨G.induce_eq_top.mp ?_, hFour⟩
  apply SimpleGraph.edgeSet_injective
  apply Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono le_top)
  simpa only [e, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, hn] using
    (show (⊤ : SimpleGraph R).edgeFinset.card ≤ (G.induce R).edgeFinset.card from by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hn]
      simpa only [e, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using hFull.ge)
