import FormalConjectures.ErdosProblems.«787»

/-! A descending greedy selection gives the logarithmic Klarner bound. -/

open Erdos787 Filter Finset

lemma OMA.kg (s : ℝ) (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < s * x) (k : ℕ) :
    ∀ S : Finset ℝ, S ⊆ A → 2 ^ k * ((A \ S).card + 1) ≤ A.card + 1 →
      ∃ B ⊆ S, k ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ∉ A := by
  induction k with
  | zero => exact fun S _ _ => ⟨∅, empty_subset _, Nat.zero_le _, by simp⟩
  | succ k ih =>
    intro S hSA hb
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have := (Nat.mul_le_mul_right ((A \ ∅).card + 1) (Nat.le_self_pow (by omega) 2 : 2 ≤ 2 ^ (k + 1))).trans hb
      simp at this
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image (s * ·) hS
    have hbad : (S.filter fun y => x + y ∈ A).card ≤ (A \ S).card :=
      card_le_card_of_injOn (x + ·) (fun y hy => mem_sdiff.2 ⟨(mem_filter.1 hy).2, fun h => by
        have := hA y (hSA (mem_filter.1 hy).1)
        have := hmax _ h
        linarith⟩) fun a _ b _ h => add_left_cancel h
    have hRS : insert x (S.filter fun y => x + y ∈ A) ⊆ S := insert_subset hx (filter_subset _ _)
    have hstep : (A \ (S \ insert x (S.filter fun y => x + y ∈ A))).card + 1 ≤ 2 * ((A \ S).card + 1) := by
      have := card_insert_le x (S.filter fun y => x + y ∈ A)
      have := card_le_card hRS
      have := card_le_card hSA
      have he := card_sdiff_of_subset hRS
      rw [card_sdiff_of_subset (sdiff_subset.trans hSA), card_sdiff_of_subset hSA, he]
      rw [card_sdiff_of_subset hSA] at hbad
      omega
    obtain ⟨B, hB, hc, hf⟩ := ih _ (sdiff_subset.trans hSA)
      ((Nat.mul_le_mul_left _ hstep).trans (by rw [← mul_assoc, ← pow_succ]; exact hb))
    have hnew (y : ℝ) (hy : y ∈ B) : x + y ∉ A := fun h =>
      (mem_sdiff.1 (hB hy)).2 (mem_insert_of_mem (mem_filter.2 ⟨(mem_sdiff.1 (hB hy)).1, h⟩))
    refine ⟨insert x B, insert_subset hx (hB.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem fun h => (mem_sdiff.1 (hB h)).2 (mem_insert_self _ _)]
      omega
    · intro a ha b hb hne
      rcases mem_insert.1 ha with rfl | h1 <;> rcases mem_insert.1 hb with rfl | h2
      · exact (hne rfl).elim
      · exact hnew b h2
      · rw [add_comm]; exact hnew a h1
      · exact hf a h1 b h2 hne

theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.klarner := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 n = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.log_pos one_lt_two (by omega))).symm⟩
  have hp := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlt := Nat.lt_pow_succ_log_self one_lt_two n
  rw [hk, pow_succ] at hp hlt
  have hg : k ≤ g ℝ n := le_g fun A hA => by
    have h : A ⊆ A.filter (0 < 1 * ·) ∪ A.filter (0 < -1 * ·) ∪ {0} := fun a ha => by
      rcases lt_trichotomy a 0 with h | h | h <;> simp [ha, h]
    have := card_le_card h
    have := card_union_le (A.filter (0 < 1 * ·)) (A.filter (0 < -1 * ·))
    have := card_union_le (A.filter (0 < 1 * ·) ∪ A.filter (0 < -1 * ·)) {0}
    obtain ⟨s, hs⟩ : ∃ s : ℝ, 2 ^ k ≤ (A.filter (0 < s * ·)).card + 1 := by
      rcases le_total (A.filter (0 < 1 * ·)).card (A.filter (0 < -1 * ·)).card with h | h
      exacts [⟨-1, by simp at *; omega⟩, ⟨1, by simp at *; omega⟩]
    obtain ⟨B, hB, hc, hf⟩ := OMA.kg s _ (fun x hx => (mem_filter.1 hx).2) k _ subset_rfl (by simpa using hs)
    exact ⟨B, hB.trans (filter_subset _ _), hc, (disjoint_restrictedSumset_iff A B).2
      fun a ha b hb hne hs => hf a ha b hb hne (mem_filter.2 ⟨hs, by
        have := (mem_filter.1 (hB ha)).2; have := (mem_filter.1 (hB hb)).2; linarith⟩)⟩
  have := Real.log_le_log (by norm_cast; omega) (show (n : ℝ) ≤ 2 ^ (k + 1) * 2 by exact_mod_cast hlt.le)
  rw [← pow_succ, Real.log_pow] at this
  have : (1 : ℝ) ≤ k := mod_cast Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.1 (by omega))
  have : (k : ℝ) ≤ g ℝ n := mod_cast hg
  push_cast at *
  nlinarith [Real.log_two_lt_d9]
