import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  have aux : ∀ m : ℕ, ∀ (V : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)) (k n : ℕ),
      V.card ≤ m →
      (∀ L ∈ E, ∃ p ∈ V, p ∈ L) →
      (∀ W ⊆ V, W.Nonempty →
        ∀ F ⊆ E, (∀ L ∈ F, ∀ p ∈ V, p ∈ L → p ∈ W) →
        ∃ p ∈ W, k * (F.filter (fun L => p ∈ L)).card ≤ n) →
      k * E.card ≤ V.card * n := by
    intro m
    induction m with
    | zero =>
      intro V E k n hm hE _
      have hV0 : V.card = 0 := Nat.le_zero.mp hm
      have hVempty : V = ∅ := Finset.card_eq_zero.mp hV0
      have hEempty : E = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro L hL
        obtain ⟨p, hpV, _⟩ := hE L hL
        rw [hVempty] at hpV
        exact Finset.notMem_empty p hpV
      simp [hV0, hEempty]
    | succ m ih =>
      intro V E k n hm hE hpeel
      by_cases hV : V.Nonempty
      · obtain ⟨p, hpV, hdeg⟩ :=
          hpeel V Finset.Subset.rfl hV E Finset.Subset.rfl (fun _ _ _ hq _ => hq)
        let V' : Finset ℝ² := V.erase p
        let E' : Finset (AffineSubspace ℝ ℝ²) := E.filter (fun L => p ∉ L)
        have hV'card : V'.card + 1 = V.card := Finset.card_erase_add_one hpV
        have hV'le : V'.card ≤ m := by omega
        have hE' : ∀ L ∈ E', ∃ q ∈ V', q ∈ L := by
          intro L hL
          obtain ⟨hLE, hpnotL⟩ := Finset.mem_filter.mp hL
          obtain ⟨q, hqV, hqL⟩ := hE L hLE
          have hqp : q ≠ p := fun h => hpnotL (h ▸ hqL)
          exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hqV⟩, hqL⟩
        have hpeel' : ∀ W ⊆ V', W.Nonempty →
            ∀ F ⊆ E', (∀ L ∈ F, ∀ q ∈ V', q ∈ L → q ∈ W) →
            ∃ q ∈ W, k * (F.filter (fun L => q ∈ L)).card ≤ n := by
          intro W hWV' hWne F hFE' hclosed
          apply hpeel W (hWV'.trans (Finset.erase_subset p V)) hWne F
            (hFE'.trans (Finset.filter_subset _ _))
          intro L hLF q hqV hqL
          have hpnotL : p ∉ L := (Finset.mem_filter.mp (hFE' hLF)).2
          have hqp : q ≠ p := fun h => hpnotL (h ▸ hqL)
          exact hclosed L hLF q (Finset.mem_erase.mpr ⟨hqp, hqV⟩) hqL
        have hih := ih V' E' k n hV'le hE' hpeel'
        have hdisj : Disjoint (E.filter (fun L => p ∈ L)) E' := by
          rw [Finset.disjoint_left]
          intro L h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : E.filter (fun L => p ∈ L) ∪ E' = E := by
          ext L
          simp only [E', Finset.mem_union, Finset.mem_filter]
          tauto
        have hEsplit : (E.filter (fun L => p ∈ L)).card + E'.card = E.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        calc
          k * E.card = k * ((E.filter (fun L => p ∈ L)).card + E'.card) := by rw [hEsplit]
          _ = k * (E.filter (fun L => p ∈ L)).card + k * E'.card := Nat.mul_add _ _ _
          _ ≤ n + V'.card * n := Nat.add_le_add hdeg hih
          _ = (V'.card + 1) * n := by ring
          _ = V.card * n := by rw [hV'card]
      · rw [Finset.not_nonempty_iff_eq_empty] at hV
        have hEempty : E = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro L hL
          obtain ⟨p, hpV, _⟩ := hE L hL
          rw [hV] at hpV
          exact Finset.notMem_empty p hpV
        simp [hV, hEempty]
  intro V E k n hE hpeel
  exact aux V.card V E k n le_rfl hE hpeel
