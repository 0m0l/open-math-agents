import OMAStatements.S_mo_121754
import Mathlib

-- Credit: @ivillar
-- Shortening by @bdharris26. Use Hall directly on the positive cells,
-- as in the support argument in Mathlib.Analysis.Convex.Birkhoff.

open Finset

private lemma matching {n s : ℕ} (X : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, X i j = s + 1) (hc : ∀ j, ∑ i, X i j = s + 1) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, 0 < X i (τ i) := by
  let f (i : Fin n) : Finset (Fin n) := {j | 0 < X i j}
  have hall (A : Finset (Fin n)) : #A ≤ #(A.biUnion f) := by
    -- All the mass of the selected rows is in their neighboring columns.
    apply le_of_mul_le_mul_right _ (Nat.succ_pos s)
    calc
      _ = ∑ i ∈ A, ∑ j ∈ A.biUnion f, X i j := by
        symm
        apply sum_const_nat
        intro i hi
        refine (sum_subset (subset_univ _) ?_).trans (hr i)
        exact fun j _ hj => Nat.eq_zero_of_not_pos fun h =>
          hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      _ ≤ ∑ i, ∑ j ∈ A.biUnion f, X i j := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [sum_comm]; exact sum_const_nat fun j _ => hc j
  obtain ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective f).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),
    fun i => (mem_filter.mp (hg i)).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_121754.main := by
  classical
  intro n s X M _ hM hr hc
  -- Give each label a permutation. Count the labels that send i to j.
  have dec (A : Finset M) (Y : Fin n → Fin n → ℕ)
      (row : ∀ i, ∑ j, Y i j = #A) (col : ∀ j, ∑ i, Y i j = #A) :
      ∃ σ : M → Equiv.Perm (Fin n), ∀ i j, (∑ m ∈ A, if σ m i = j then 1 else 0) = Y i j := by
    induction A using Finset.induction_on generalizing Y with
    | empty =>
      exact ⟨fun _ => 1, fun i j => by
        rw [(sum_eq_zero_iff.mp (row i)) j (mem_univ _)]; simp⟩
    | @insert a A ha ih =>
      simp only [card_insert_of_notMem ha] at row col
      obtain ⟨τ, hτ⟩ := matching Y row col
      let P (i j : Fin n) := if τ i = j then 1 else 0
      have bound (i j) : P i j ≤ Y i j := by
        unfold P
        split
        · subst j; exact hτ i
        · exact Nat.zero_le _
      obtain ⟨σ, hσ⟩ := ih (fun i j => Y i j - P i j)
        (fun i => by rw [sum_tsub_distrib _ (fun j _ => bound i j), row]; simp [P])
        (fun j => by
          rw [sum_tsub_distrib _ (fun i _ => bound i j), col]
          simp [P, ← Equiv.eq_symm_apply])
      refine ⟨Function.update σ a τ, fun i j => ?_⟩
      rw [sum_insert ha, Function.update_self, ← Nat.add_sub_of_le (bound i j), ← hσ i j]
      congr 1
      exact sum_congr rfl fun m hm => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hm ha)]
  obtain ⟨σ, hσ⟩ := dec univ X (by simpa [hM] using hr) (by simpa [hM] using hc)
  exact ⟨fun i j => univ.filter fun m => σ m i = j, by simpa only [card_filter] using hσ,
    fun i m => by simp, fun j m => by simp [← Equiv.eq_symm_apply]⟩
