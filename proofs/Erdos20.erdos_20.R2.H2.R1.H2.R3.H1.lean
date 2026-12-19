import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1_H2_R3
import Mathlib

-- Step Erdos20.erdos_20.R2.H2.R1.H2.R3.H1: Induction on k with the stronger bound t^k < card + t: take a largest pairwise intersecting subfamily M; if it has at most t sets, every other set is disjoint from a member of M, so some member has more than t^(k-1) - t sets disjoint from it, and the induction hypothesis applies there.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3.H1 := by
  show ∀ k t n : ℕ, 3 ≤ k → k ≤ t → ∀ F : Finset (Finset (Fin n)), t ^ k < F.card →
    (∃ S ⊆ F, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = ∅) ∨
    (∃ S ⊆ F, t < S.card ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → 0 < (A ∩ B).card)
  intro k t n hk hkt F hF
  classical
  -- stronger statement by induction on k: more than t^k - t sets suffice
  have key : ∀ t : ℕ, 2 ≤ t → ∀ k : ℕ, 1 ≤ k → ∀ V : Finset (Finset (Fin n)),
      t ^ k < V.card + t →
      (∃ S ⊆ V, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = ∅) ∨
      (∃ S ⊆ V, t < S.card ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → 0 < (A ∩ B).card) := by
    intro t ht k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro V hV
      left
      rw [pow_one] at hV
      obtain ⟨A, hA⟩ : V.Nonempty := by
        rw [← Finset.card_pos]; omega
      refine ⟨{A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A, ?_⟩
      intro X hX Y hY hXY
      rw [Finset.mem_singleton] at hX hY
      exact absurd (hX.trans hY.symm) hXY
    | succ k hk ih =>
      intro V hV
      -- a largest pairwise intersecting subfamily
      obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
        (V.powerset.filter (fun S => ∀ A ∈ S, ∀ B ∈ S, A ≠ B → 0 < (A ∩ B).card)) Finset.card
        ⟨∅, by simp⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hM
      obtain ⟨hMV, hMint⟩ := hM
      by_cases hMt : t < M.card
      · exact Or.inr ⟨M, hMV, hMt, hMint⟩
      -- every set outside M is disjoint from a member of M
      have hcover : ∀ v ∈ V, v ∉ M → ∃ m ∈ M, v ∩ m = ∅ := by
        intro v hv hvM
        by_contra hcon
        push Not at hcon
        have hins : insert v M ∈
            V.powerset.filter (fun S => ∀ A ∈ S, ∀ B ∈ S, A ≠ B → 0 < (A ∩ B).card) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hv hMV, ?_⟩
          intro A hA B hB hAB
          rcases Finset.mem_insert.mp hA with rfl | hA' <;>
            rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact absurd rfl hAB
          · exact Finset.card_pos.mpr (hcon B hB')
          · rw [Finset.inter_comm]
            exact Finset.card_pos.mpr (hcon A hA')
          · exact hMint A hA' B hB' hAB
        have h := hmax _ hins
        rw [Finset.card_insert_of_notMem hvM] at h
        omega
      by_cases hbig : ∃ m ∈ M, t ^ k < (V.filter (fun v => v ≠ m ∧ v ∩ m = ∅)).card + t
      · obtain ⟨m, hm, hmbig⟩ := hbig
        rcases ih _ hmbig with ⟨S, hSsub, hScard, hSdis⟩ | ⟨S, hSsub, hScard, hSint⟩
        · left
          have hmS : m ∉ S := fun h => ((Finset.mem_filter.mp (hSsub h)).2.1) rfl
          refine ⟨insert m S, ?_, ?_, ?_⟩
          · exact Finset.insert_subset (hMV hm) (fun x hx => (Finset.mem_filter.mp (hSsub hx)).1)
          · rw [Finset.card_insert_of_notMem hmS, hScard]
          · intro A hA B hB hAB
            rcases Finset.mem_insert.mp hA with rfl | hA' <;>
              rcases Finset.mem_insert.mp hB with rfl | hB'
            · exact absurd rfl hAB
            · rw [Finset.inter_comm]
              exact (Finset.mem_filter.mp (hSsub hB')).2.2
            · exact (Finset.mem_filter.mp (hSsub hA')).2.2
            · exact hSdis A hA' B hB' hAB
        · right
          exact ⟨S, fun x hx => (Finset.mem_filter.mp (hSsub hx)).1, hScard, hSint⟩
      · exfalso
        push Not at hbig
        have hsub : V ⊆ M ∪ M.biUnion (fun m => V.filter (fun v => v ≠ m ∧ v ∩ m = ∅)) := by
          intro v hv
          by_cases hvM : v ∈ M
          · exact Finset.mem_union_left _ hvM
          · obtain ⟨m, hm, hd⟩ := hcover v hv hvM
            refine Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hv, ?_, hd⟩⟩)
            intro h
            exact hvM (by rw [h]; exact hm)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le M
          (M.biUnion (fun m => V.filter (fun v => v ≠ m ∧ v ∩ m = ∅)))
        have h3 : (M.biUnion (fun m => V.filter (fun v => v ≠ m ∧ v ∩ m = ∅))).card
            ≤ M.card * (t ^ k - t) := by
          refine Finset.card_biUnion_le_card_mul _ _ _ (fun m hm => ?_)
          have h := hbig m hm
          omega
        have hMle : M.card ≤ t := Nat.le_of_not_lt hMt
        have htk : t ≤ t ^ k := by
          calc t = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ k := Nat.pow_le_pow_right (by omega) hk
        have h4 : M.card * (t ^ k - t) ≤ t * (t ^ k - t) := Nat.mul_le_mul_right _ hMle
        have h5 : t * (t ^ k - t) + 2 * t ≤ t ^ (k + 1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htk
          rw [pow_succ, hd, Nat.add_sub_cancel_left]
          nlinarith [Nat.mul_le_mul_right t ht, Nat.zero_le d]
        omega
  exact key t (by omega) k (by omega) F (by omega)
