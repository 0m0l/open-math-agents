import OMAStatements.S_mo_115069
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  intro α _ s k
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro F _ _
    exact ⟨∅, Finset.empty_subset _, rfl, ∅, by simp⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction s with
  | zero =>
    intro F hF hc
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hc
    exfalso
    have hsub : F ⊆ {∅} := fun A hA => by simp [Finset.card_eq_zero.1 (hF A hA)]
    have := Finset.card_le_card hsub
    simp at this
    omega
  | succ s ih =>
    intro F hF hc
    by_cases hdis : ∃ M ⊆ F, M.card = m + 1 ∧ (M : Set (Finset α)).PairwiseDisjoint id
    · obtain ⟨M, hM, hMc, hMd⟩ := hdis
      exact ⟨M, hM, hMc, ∅, fun A hA B hB hAB => Finset.disjoint_iff_inter_eq_empty.1 (hMd hA hB hAB)⟩
    push_neg at hdis
    let D := F.powerset.filter (fun M : Finset (Finset α) => (↑M : Set (Finset α)).PairwiseDisjoint id)
    have hDne : D.Nonempty := ⟨∅, by simp [D]⟩
    obtain ⟨M, hMD, hMmax⟩ := D.exists_max_image Finset.card hDne
    simp only [D, Finset.mem_filter, Finset.mem_powerset] at hMD
    have hMc : M.card ≤ m := by
      by_contra h
      push_neg at h
      obtain ⟨M', hM'M, hM'c⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ M.card by omega)
      exact hdis M' (hM'M.trans hMD.1) hM'c (hMD.2.subset hM'M)
    let U := M.biUnion id
    have hU : U.card ≤ (s + 1) * m := by
      calc U.card ≤ M.card * (s + 1) :=
            Finset.card_biUnion_le_card_mul M id (s + 1) fun A hA => (hF A (hMD.1 hA)).le
        _ ≤ (s + 1) * m := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hMc
    have hmeet : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
      intro A hA
      by_contra hno
      push_neg at hno
      by_cases hAM : A ∈ M
      · have hne : A.Nonempty := Finset.card_pos.1 (by rw [hF A hA]; omega)
        obtain ⟨x, hx⟩ := hne
        exact hno x (Finset.mem_biUnion.2 ⟨A, hAM, hx⟩) hx
      · have hins : insert A M ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hA hMD.1, ?_⟩
          rw [Finset.coe_insert]
          refine hMD.2.insert fun B hB _ => ?_
          rw [id, id, Finset.disjoint_left]
          intro x hxA hxB
          exact hno x (Finset.mem_biUnion.2 ⟨B, Finset.mem_coe.1 hB, hxB⟩) hxA
        have := hMmax _ hins
        rw [Finset.card_insert_of_notMem hAM] at this
        omega
    have hcover : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
      intro A hA
      obtain ⟨x, hxU, hxA⟩ := hmeet A hA
      exact Finset.mem_biUnion.2 ⟨x, hxU, Finset.mem_filter.2 ⟨hA, hxA⟩⟩
    have hbig : ∃ x ∈ U, s.factorial * m ^ s < (F.filter (fun A => x ∈ A)).card := by
      by_contra hno
      push_neg at hno
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_biUnion_le_card_mul U (fun x => F.filter (fun A => x ∈ A)) _ hno
      have h4 : U.card * (s.factorial * m ^ s) ≤ (s + 1).factorial * m ^ (s + 1) := by
        calc U.card * (s.factorial * m ^ s) ≤ ((s + 1) * m) * (s.factorial * m ^ s) :=
              Nat.mul_le_mul_right _ hU
          _ = (s + 1).factorial * m ^ (s + 1) := by rw [Nat.factorial_succ, pow_succ]; ring
      omega
    obtain ⟨x, hxU, hx⟩ := hbig
    have hinj : Set.InjOn (fun A => A.erase x) (F.filter (fun A => x ∈ A) : Set (Finset α)) := by
      intro A hA B hB h
      have hxA := (Finset.mem_filter.1 hA).2
      have hxB := (Finset.mem_filter.1 hB).2
      replace h : A.erase x = B.erase x := h
      rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, h]
    have hF'c : ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)).card =
        (F.filter (fun A => x ∈ A)).card := Finset.card_image_of_injOn hinj
    have hF' : ∀ A ∈ (F.filter (fun A => x ∈ A)).image (fun A => A.erase x), A.card = s := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
      have hB' := Finset.mem_filter.1 hB
      rw [Finset.card_erase_of_mem hB'.2, hF B hB'.1]
      rfl
    obtain ⟨S', hS'F', hS'c, Y, hY⟩ := ih _ hF' (by rw [hF'c]; exact hx)
    have hxS : ∀ A ∈ S', x ∉ A := by
      intro A hA
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.1 (hS'F' hA)
      exact Finset.notMem_erase x C
    refine ⟨S'.image (insert x), ?_, ?_, insert x Y, ?_⟩
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 (hS'F' hA')
      have hB' := Finset.mem_filter.1 hB
      rw [Finset.insert_erase hB'.2]
      exact hB'.1
    · rw [Finset.card_image_of_injOn]
      · exact hS'c
      · intro A hA B hB h
        replace h : insert x A = insert x B := h
        rw [← Finset.erase_insert (hxS A hA), ← Finset.erase_insert (hxS B hB), h]
    · intro A hA B hB hAB
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hB
      have hne : A' ≠ B' := fun h => hAB (by rw [h])
      rw [← Finset.insert_inter_distrib, hY A' hA' B' hB' hne]
