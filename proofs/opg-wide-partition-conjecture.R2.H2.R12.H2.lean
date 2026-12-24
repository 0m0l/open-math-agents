import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R12

-- Step opg-wide-partition-conjecture.R2.H2.R12.H2: hypothesis H2 of reduction opg-wide-partition-conjecture.R2.H2.R12
-- Credit: @Faisven22

namespace OMA.P_opg_wide_partition_conjecture_R2_H2_R12_H2

open OMA.S_opg_wide_partition_conjecture

/-! ## 1. Cyclic shift Latin tableaux -/

private def cyc (L s j : ℕ) : ℕ := (j + s) % L + 1

private theorem cyc_mem {L s j : ℕ} (hL : 0 < L) : cyc L s j ∈ Finset.Icc 1 L := by
  have h : (j + s) % L < L := Nat.mod_lt _ hL
  simp only [cyc, Finset.mem_Icc]
  omega

private theorem cyc_injOn {L s : ℕ} (_hL : 0 < L) : Set.InjOn (cyc L s) (Set.Iio L) := by
  intro j hj j' hj' h
  simp only [Set.mem_Iio] at hj hj'
  simp only [cyc] at h
  have hmod : (j + s) % L = (j' + s) % L := by omega
  have h2 : j ≡ j' [MOD L] := Nat.ModEq.add_right_cancel' s hmod
  exact h2.eq_of_lt_of_lt hj hj'

private theorem cyclic_collision_iff {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B) :
    (∃ j, j < B ∧ cyc A s j = cyc B t j) ↔ (s = t ∨ (s = t + (A - B) ∧ 0 < t)) := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  constructor
  · rintro ⟨j, hj, heq⟩
    set k := (j + s) / A with hk
    set l := (j + t) / B with hl
    set x := (j + s) % A with hx
    have hxs : x = (j + t) % B := by
      simp only [cyc] at heq
      omega
    have h1 : j + s = k * A + x := by
      have := Nat.div_add_mod (j + s) A
      simp only [hk, hx, Nat.mul_comm]
      omega
    have h2 : j + t = l * B + x := by
      have := Nat.div_add_mod (j + t) B
      simp only [hl, hxs, Nat.mul_comm]
      omega
    have hxlt : x < B := by
      rw [hxs]
      exact Nat.mod_lt _ hB
    have hk2 : k < 2 := by
      rw [hk, Nat.div_lt_iff_lt_mul hA]
      omega
    have hl2 : l < 2 := by
      rw [hl, Nat.div_lt_iff_lt_mul hB]
      omega
    interval_cases k
    · interval_cases l
      · left; omega
      · omega
    · interval_cases l
      · omega
      · right; refine ⟨by omega, by omega⟩
  · rintro (hst | ⟨hst, ht0⟩)
    · subst hst
      refine ⟨0, hB, ?_⟩
      simp only [cyc, Nat.zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le ht hBA), Nat.mod_eq_of_lt ht]
    · refine ⟨B - t, by omega, ?_⟩
      have hBt : B - t + t = B := Nat.sub_add_cancel (le_of_lt ht)
      have hA' : B - t + s = A := by omega
      simp only [cyc, hBt, hA', Nat.mod_self, Nat.zero_add]

private theorem cyclic_safe {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (h1 : s ≠ t) (h2 : ¬ (s = t + (A - B) ∧ 0 < t)) :
    ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  intro j hj hcon
  rcases (cyclic_collision_iff hBA hB hs ht).mp ⟨j, hj, hcon⟩ with h | h
  · exact h1 h
  · exact h2 h

private theorem cyclic_safe_zero {A B s : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (h0 : s ≠ 0) :
    ∀ j, j < B → cyc A s j ≠ cyc B 0 j := by
  refine cyclic_safe hBA hB hs hB h0 ?_
  rintro ⟨_, hpos⟩
  omega

private theorem cyclic_safe_lt {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (hst : s < t) : ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  refine cyclic_safe hBA hB hs ht (by omega) ?_
  rintro ⟨h, _⟩
  omega

private theorem isLatin_of_cyclic {m : Multiset ℕ} (s : ℕ → ℕ)
    (hc : ∀ i i' j, i < i' → rowLen m i ≠ 0 → rowLen m i' ≠ 0 → j < rowLen m i' →
      cyc (rowLen m i) (s i) j ≠ cyc (rowLen m i') (s i') j) :
    IsLatin m := by
  refine ⟨fun i j => cyc (rowLen m i) (s i) j, ?_, ?_⟩
  · intro i
    by_cases h0 : rowLen m i = 0
    · rw [h0]
      exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
        fun a ha _ _ _ => absurd ha (by simp)⟩
    · exact ⟨fun j _ => cyc_mem (Nat.pos_of_ne_zero h0), cyc_injOn (Nat.pos_of_ne_zero h0)⟩
  · intro i i' j hne hji hji'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hc i i' j h (by omega) (by omega) hji'
    · exact (hc i' i j h (by omega) (by omega) hji).symm

/-! ## 2. Infinite cyclic families -/

private theorem sortedParts_three {r0 r1 r2 : ℕ} (h01 : r1 ≤ r0) (h12 : r2 ≤ r1) :
    sortedParts (r0 ::ₘ r1 ::ₘ r2 ::ₘ 0) = [r0, r1, r2] := by
  have hcoe : (([r0, r1, r2] : List ℕ) : Multiset ℕ) = r0 ::ₘ r1 ::ₘ r2 ::ₘ 0 := rfl
  rw [sortedParts, ← hcoe, Multiset.coe_sort]
  refine List.mergeSort_eq_self (r := (· ≥ ·)) ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
  all_goals simp [h01, h12, le_trans h12 h01]

private theorem sortedParts_four {r0 r1 r2 r3 : ℕ} (h01 : r1 ≤ r0) (h12 : r2 ≤ r1) (h23 : r3 ≤ r2) :
    sortedParts (r0 ::ₘ r1 ::ₘ r2 ::ₘ r3 ::ₘ 0) = [r0, r1, r2, r3] := by
  have hcoe : (([r0, r1, r2, r3] : List ℕ) : Multiset ℕ) = r0 ::ₘ r1 ::ₘ r2 ::ₘ r3 ::ₘ 0 := rfl
  rw [sortedParts, ← hcoe, Multiset.coe_sort]
  refine List.mergeSort_eq_self (r := (· ≥ ·)) ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil)))
  all_goals simp [h01, h12, h23, le_trans h12 h01, le_trans h23 h12, le_trans (le_trans h23 h12) h01]

private theorem latin_aac {a c : ℕ} (hc : 0 < c) (hca : c < a) (ha : 3 ≤ a) :
    IsLatin (a ::ₘ a ::ₘ c ::ₘ 0) := by
  let s : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then 2 else 0
  have hsp : sortedParts (a ::ₘ a ::ₘ c ::ₘ 0) = [a, a, c] :=
    sortedParts_three (le_refl a) (le_of_lt hca)
  refine isLatin_of_cyclic s ?_
  intro i i' j hii hi hi' hj
  have hrl : ∀ k, rowLen (a ::ₘ a ::ₘ c ::ₘ 0) k = ([a, a, c] : List ℕ).getD k 0 := by
    intro k; simp only [rowLen, hsp]
  rw [hrl i] at hi ⊢
  rw [hrl i'] at hi' hj ⊢
  rcases i with _ | _ | _ | i3
  · rcases i' with _ | _ | _ | i'3
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_lt (le_refl a) (by omega) (by omega) (by omega) (by omega) j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (le_of_lt hca) hc (by omega) (by omega) j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | i'3
    · omega
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (le_of_lt hca) hc (by omega) (by omega) j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | i'3
    · omega
    · omega
    · omega
    · simp [List.getD] at hi'
  · simp [List.getD] at hi

private theorem latin_aabc {a b c : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (ha : 5 ≤ a) :
    IsLatin (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) := by
  let s0 : ℕ := if a - b = 1 then 3 else 2
  let s1 : ℕ := if a - b = 1 then 4 else if a - b = 2 then 4 else 3
  let s : ℕ → ℕ := fun i => if i = 0 then s0 else if i = 1 then s1 else if i = 2 then 1 else 0
  have hs0_lt : s0 < a := by dsimp [s0]; split_ifs <;> omega
  have hs1_lt : s1 < a := by dsimp [s1]; split_ifs <;> omega
  have hs01 : s0 < s1 := by dsimp [s0, s1]; split_ifs <;> omega
  have hs0_pos : s0 ≠ 0 := by simp only [s0]; split_ifs <;> omega
  have hs1_pos : s1 ≠ 0 := by simp only [s1]; split_ifs <;> omega
  have hs0_ne1 : s0 ≠ 1 := by simp only [s0]; split_ifs <;> omega
  have hs1_ne1 : s1 ≠ 1 := by simp only [s1]; split_ifs <;> omega
  have hs0_gap : s0 ≠ 1 + (a - b) := by simp only [s0]; split_ifs <;> omega
  have hs1_gap : s1 ≠ 1 + (a - b) := by simp only [s1]; split_ifs <;> omega
  have hsp : sortedParts (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) = [a, a, b, c] :=
    sortedParts_four (le_refl a) (le_of_lt hba) (le_of_lt hcb)
  refine isLatin_of_cyclic s ?_
  intro i i' j hii hi hi' hj
  have hrl : ∀ k, rowLen (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) k = ([a, a, b, c] : List ℕ).getD k 0 := by
    intro k; simp only [rowLen, hsp]
  rw [hrl i] at hi ⊢
  rw [hrl i'] at hi' hj ⊢
  rcases i with _ | _ | _ | _ | i4
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_lt (le_refl a) (by omega) hs0_lt hs1_lt hs01 j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe (le_of_lt hba) (by omega) hs0_lt (by omega) hs0_ne1 (by rintro ⟨h, _⟩; exact hs0_gap h) j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (by omega) hc hs0_lt hs0_pos j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe (le_of_lt hba) (by omega) hs1_lt (by omega) hs1_ne1 (by rintro ⟨h, _⟩; exact hs1_gap h) j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (by omega) hc hs1_lt hs1_pos j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · omega
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (le_of_lt hcb) hc (by omega) (by omega) j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · omega
    · omega
    · omega
    · simp [List.getD] at hi'
  · simp [List.getD] at hi

private theorem latin_d33c {d c : ℕ} (hc : 0 < c) (hc3 : c < 3) (hd : 6 ≤ d) :
    IsLatin (d ::ₘ 3 ::ₘ 3 ::ₘ c ::ₘ 0) := by
  let s : ℕ → ℕ := fun i => if i = 0 then 3 else if i = 1 then 1 else if i = 2 then 2 else 0
  have hsp : sortedParts (d ::ₘ 3 ::ₘ 3 ::ₘ c ::ₘ 0) = [d, 3, 3, c] :=
    sortedParts_four (by omega) (le_refl 3) (le_of_lt hc3)
  refine isLatin_of_cyclic s ?_
  intro i i' j hii hi hi' hj
  have hrl : ∀ k, rowLen (d ::ₘ 3 ::ₘ 3 ::ₘ c ::ₘ 0) k = ([d, 3, 3, c] : List ℕ).getD k 0 := by
    intro k; simp only [rowLen, hsp]
  rw [hrl i] at hi ⊢
  rw [hrl i'] at hi' hj ⊢
  rcases i with _ | _ | _ | _ | i4
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe (by omega) (by omega) (by omega) (by omega) (by omega) (by rintro ⟨h, _⟩; omega) j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe (by omega) (by omega) (by omega) (by omega) (by omega) (by rintro ⟨h, _⟩; omega) j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (by omega) hc (by omega) (by omega) j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_lt (le_refl 3) (by omega) (by omega) (by omega) (by omega) j hj
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (le_of_lt hc3) hc (by omega) (by omega) j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · omega
    · omega
    · simp [List.getD, s] at hj ⊢
      exact cyclic_safe_zero (le_of_lt hc3) hc (by omega) (by omega) j hj
    · simp [List.getD] at hi'
  · rcases i' with _ | _ | _ | _ | i'4
    · omega
    · omega
    · omega
    · omega
    · simp [List.getD] at hi'
  · simp [List.getD] at hi

/-! ## 3. Explicit finite tableaux -/

private def checkTableau (lens : List ℕ) (rows : List (List ℕ)) : Bool :=
  decide (rows.length = lens.length) &&
  (List.range lens.length).all (fun i =>
    let L := lens.getD i 0
    let r := rows.getD i []
    decide (r.length = L) &&
    (List.range L).all (fun j =>
      let v := r.getD j 0
      decide (1 ≤ v ∧ v ≤ L) &&
      (List.range L).all (fun j' => decide (j ≠ j' → r.getD j 0 ≠ r.getD j' 0)))) &&
  (List.range lens.length).all (fun i =>
    (List.range lens.length).all (fun i' =>
      let Li := lens.getD i 0
      let Li' := lens.getD i' 0
      (List.range (min Li Li')).all (fun j =>
        decide (i ≠ i' → (rows.getD i []).getD j 0 ≠ (rows.getD i' []).getD j 0))))

private theorem isLatin_of_checkTableau {m : Multiset ℕ} {lens : List ℕ} {rows : List (List ℕ)}
    (hsp : sortedParts m = lens) (hok : checkTableau lens rows = true) : IsLatin m := by
  have h1 : decide (rows.length = lens.length) = true ∧
      (List.range lens.length).all (fun i =>
        let L := lens.getD i 0
        let r := rows.getD i []
        decide (r.length = L) &&
        (List.range L).all (fun j =>
          let v := r.getD j 0
          decide (1 ≤ v ∧ v ≤ L) &&
          (List.range L).all (fun j' => decide (j ≠ j' → r.getD j 0 ≠ r.getD j' 0)))) = true := by
    simp only [checkTableau, Bool.and_eq_true] at hok
    exact hok.1
  have hcol : (List.range lens.length).all (fun i =>
      (List.range lens.length).all (fun i' =>
        let Li := lens.getD i 0
        let Li' := lens.getD i' 0
        (List.range (min Li Li')).all (fun j =>
          decide (i ≠ i' → (rows.getD i []).getD j 0 ≠ (rows.getD i' []).getD j 0)))) = true := by
    simp only [checkTableau, Bool.and_eq_true] at hok
    exact hok.2
  refine ⟨fun i j => (rows.getD i []).getD j 0, ?_, ?_⟩
  · intro i
    have hrl : rowLen m i = lens.getD i 0 := by simp [rowLen, hsp]
    rw [hrl]
    by_cases hi : i < lens.length
    · have hi' := List.all_eq_true.mp h1.2 i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true] at hi'
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' := List.all_eq_true.mp hi'.2 j (List.mem_range.mpr hj)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
        exact Finset.mem_Icc.mpr hj'.1
      · intro j hj j' hj' heq
        simp only [Set.mem_Iio] at hj hj'
        by_contra hne
        have hj1 := List.all_eq_true.mp hi'.2 j (List.mem_range.mpr hj)
        simp only [Bool.and_eq_true] at hj1
        have hj2 := List.all_eq_true.mp hj1.2 j' (List.mem_range.mpr hj')
        simp only [decide_eq_true_eq] at hj2
        exact hj2 hne heq
    · have h0 : lens.getD i 0 = 0 := List.getD_eq_default lens 0 (by omega)
      rw [h0]
      exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
        fun a ha _ _ _ => absurd ha (by simp)⟩
  · intro i i' j hne hji hji'
    have hrl : ∀ k, rowLen m k = lens.getD k 0 := fun k => by simp [rowLen, hsp]
    rw [hrl i] at hji
    rw [hrl i'] at hji'
    have hi : i < lens.length := by
      by_contra hge
      rw [List.getD_eq_default lens 0 (by omega)] at hji
      omega
    have hi' : i' < lens.length := by
      by_contra hge
      rw [List.getD_eq_default lens 0 (by omega)] at hji'
      omega
    have hc1 := List.all_eq_true.mp hcol i (List.mem_range.mpr hi)
    have hc2 := List.all_eq_true.mp hc1 i' (List.mem_range.mpr hi')
    have hc3 := List.all_eq_true.mp hc2 j (List.mem_range.mpr (lt_min hji hji'))
    simp only [decide_eq_true_eq] at hc3
    exact hc3 hne

/-! ## 4. Non-wide subpartitions -/

private theorem not_dom_221 :
    ¬ Dominates (sortedParts (2 ::ₘ 2 ::ₘ 1 ::ₘ 0)) (conjugate (2 ::ₘ 2 ::ₘ 1 ::ₘ 0)) := by
  intro h
  have h1 := h 1
  have hs : sortedParts (2 ::ₘ 2 ::ₘ 1 ::ₘ 0) = [2, 2, 1] :=
    sortedParts_three (by omega) (by omega)
  rw [hs] at h1
  have hc : conjugate (2 ::ₘ 2 ::ₘ 1 ::ₘ 0) = [3, 2] := by decide
  rw [hc] at h1
  simp at h1

private theorem not_dom_3321 :
    ¬ Dominates (sortedParts (3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0)) (conjugate (3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0)) := by
  intro h
  have h1 := h 1
  have hs : sortedParts (3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0) = [3, 3, 2, 1] :=
    sortedParts_four (by omega) (by omega) (by omega)
  rw [hs] at h1
  have hc : conjugate (3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0) = [4, 3, 2] := by decide
  rw [hc] at h1
  simp at h1

private theorem not_dom_4332 :
    ¬ Dominates (sortedParts (4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0)) (conjugate (4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0)) := by
  intro h
  have h2 := h 2
  have hs : sortedParts (4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0) = [4, 3, 3, 2] :=
    sortedParts_four (by omega) (by omega) (by omega)
  rw [hs] at h2
  have hc : conjugate (4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0) = [4, 4, 3, 1] := by decide
  rw [hc] at h2
  simp at h2

end OMA.P_opg_wide_partition_conjecture_R2_H2_R12_H2

open OMA.S_opg_wide_partition_conjecture OMA.P_opg_wide_partition_conjecture_R2_H2_R12_H2

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R12.H2 := by
  intro n lam a hcount huniq hsmall hcard hnot_inner hwide
  set L := sortedParts lam.parts with hLdef
  have hcoe : (L : Multiset ℕ) = lam.parts := by
    simp [L, sortedParts]
  have hlen : L.length = lam.parts.card := by
    rw [← Multiset.coe_card, hcoe]
  have hpair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort ..
  have hpos : ∀ x ∈ L, 0 < x := by
    intro x hx
    have : x ∈ lam.parts := by rw [← hcoe]; exact Multiset.mem_coe.mpr hx
    exact lam.parts_pos this
  have hcntL : L.count a = 2 := by
    rw [← Multiset.coe_count, hcoe]; exact hcount
  have huniqL : ∀ b, b ≠ a → L.count b ≤ 1 := by
    intro b hb
    rw [← Multiset.coe_count, hcoe]; exact huniq b hb
  have hsmallL : ∃ b, b ∈ L ∧ b < a := by
    obtain ⟨b, hb, hba⟩ := hsmall
    rw [← hcoe] at hb
    exact ⟨b, Multiset.mem_coe.mp hb, hba⟩
  match hL : L with
  | [] =>
    simp at hcntL
  | [r0] =>
    have : ([r0] : List ℕ).count a ≤ 1 := by
      simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
    omega
  | [r0, r1] =>
    obtain ⟨b, hb, hba⟩ := hsmallL
    have hcount_le : ([r0, r1] : List ℕ).count a ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;>
      · simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
    omega
  | [r0, r1, r2] =>
    have h01 : r1 ≤ r0 := by simp [List.pairwise_cons] at hpair; exact hpair.1.1
    have h12 : r2 ≤ r1 := by simp [List.pairwise_cons] at hpair; exact hpair.2
    have hr2_pos : 0 < r2 := hpos r2 (by simp)
    obtain ⟨b, hb, hba⟩ := hsmallL
    have hr2_lt : r2 < a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> omega
    have hr0_eq : r0 = a := by
      by_contra hne
      have : ([r0, r1, r2] : List ℕ).count a ≤ 1 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      omega
    have hr1_eq : r1 = a := by
      by_contra hne
      have : ([r0, r1, r2] : List ℕ).count a ≤ 1 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      omega
    subst r0; subst r1
    have hparts : lam.parts = a ::ₘ a ::ₘ r2 ::ₘ 0 := hcoe.symm
    rw [hparts] at hwide ⊢
    by_cases ha3 : 3 ≤ a
    · exact latin_aac hr2_pos hr2_lt ha3
    · have ha2 : a = 2 := by omega
      have hr2_1 : r2 = 1 := by omega
      subst ha2 hr2_1
      exact absurd (hwide _ (le_refl _)) not_dom_221
  | [r0, r1, r2, r3] =>
    have h01 : r1 ≤ r0 := by simp [List.pairwise_cons] at hpair; exact hpair.1.1
    have h12 : r2 ≤ r1 := by simp [List.pairwise_cons] at hpair; exact hpair.2.1.1
    have h23 : r3 ≤ r2 := by simp [List.pairwise_cons] at hpair; exact hpair.2.2
    have hr3_pos : 0 < r3 := hpos r3 (by simp)
    obtain ⟨b, hb, hba⟩ := hsmallL
    have hr3_lt : r3 < a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hparts : lam.parts = r0 ::ₘ r1 ::ₘ r2 ::ₘ r3 ::ₘ 0 := hcoe.symm
    -- Either r0 = a (so r0 = r1 = a > r2 > r3) or r0 > a (so r1 = r2 = a > r3)
    by_cases hr0a : r0 = a
    · subst r0
      have hr1_eq : r1 = a := by
        by_contra hne
        have : ([a, r1, r2, r3] : List ℕ).count a ≤ 1 := by
          simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
        omega
      subst r1
      have hr2_ne : r2 ≠ a := by
        intro heq; subst r2
        have : ([a, a, a, r3] : List ℕ).count a = 3 := by
          simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
        omega
      have hr2_lt : r2 < a := by omega
      have hr3_lt2 : r3 < r2 := by
        by_contra hge
        have heq : r3 = r2 := by omega
        subst r3
        have hle := huniqL r2 (by omega)
        have hge2 : 2 ≤ ([a, a, r2, r2] : List ℕ).count r2 := by
          simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
        omega
      rw [hparts] at hwide ⊢
      by_cases ha5 : 5 ≤ a
      · exact latin_aabc hr3_pos hr3_lt2 hr2_lt ha5
      · by_cases ha4 : a = 4
        · subst ha4
          have hr2_cases : r2 = 2 ∨ r2 = 3 := by omega
          rcases hr2_cases with rfl | rfl
          · have : r3 = 1 := by omega
            subst this
            exact isLatin_of_checkTableau (sortedParts_four (by omega) (by omega) (by omega))
              (rows := [[3, 4, 1, 2], [4, 3, 2, 1], [2, 1], [1]]) (by decide)
          · have hr3_cases : r3 = 1 ∨ r3 = 2 := by omega
            rcases hr3_cases with rfl | rfl
            · exact isLatin_of_checkTableau (sortedParts_four (by omega) (by omega) (by omega))
                (rows := [[2, 3, 4, 1], [4, 2, 1, 3], [3, 1, 2], [1]]) (by decide)
            · exact isLatin_of_checkTableau (sortedParts_four (by omega) (by omega) (by omega))
                (rows := [[3, 4, 1, 2], [4, 3, 2, 1], [2, 1, 3], [1, 2]]) (by decide)
        · have ha3 : a = 3 := by omega
          have hr2_2 : r2 = 2 := by omega
          have hr3_1 : r3 = 1 := by omega
          subst ha3 hr2_2 hr3_1
          exact absurd (hwide _ (le_refl _)) not_dom_3321
    · have hr1_eq : r1 = a := by
        by_contra hne
        have : ([r0, r1, r2, r3] : List ℕ).count a ≤ 1 := by
          simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
        omega
      have hr2_eq : r2 = a := by
        by_contra hne
        have : ([r0, r1, r2, r3] : List ℕ).count a ≤ 1 := by
          simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
        omega
      subst r1; subst r2
      have hr0_gt : a < r0 := by omega
      have ha_lt4 : a < 4 := by
        by_contra hge
        exact hnot_inner ⟨r0, r3, hr3_pos, hr3_lt, hr0_gt, by omega, hparts⟩
      rw [hparts] at hwide ⊢
      have ha_cases : a = 2 ∨ a = 3 := by omega
      rcases ha_cases with rfl | rfl
      · have hr3_1 : r3 = 1 := by omega
        subst hr3_1
        have hsub : (2 ::ₘ 2 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ r0 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0 :=
          Multiset.le_cons_self _ r0
        exact absurd (hwide _ hsub) not_dom_221
      · by_cases hr0_6 : 6 ≤ r0
        · exact latin_d33c hr3_pos hr3_lt hr0_6
        · have hr0_cases : r0 = 4 ∨ r0 = 5 := by omega
          have hr3_cases : r3 = 1 ∨ r3 = 2 := by omega
          rcases hr0_cases with rfl | rfl <;> rcases hr3_cases with rfl | rfl
          · exact isLatin_of_checkTableau (sortedParts_four (by omega) (by omega) (by omega))
              (rows := [[4, 2, 3, 1], [2, 3, 1], [3, 1, 2], [1]]) (by decide)
          · exact absurd (hwide _ (le_refl _)) not_dom_4332
          · exact isLatin_of_checkTableau (sortedParts_four (by omega) (by omega) (by omega))
              (rows := [[4, 2, 3, 1, 5], [2, 3, 1], [3, 1, 2], [1]]) (by decide)
          · exact isLatin_of_checkTableau (sortedParts_four (by omega) (by omega) (by omega))
              (rows := [[4, 5, 3, 1, 2], [3, 1, 2], [2, 3, 1], [1, 2]]) (by decide)
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen
    omega
