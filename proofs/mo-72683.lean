import OMAStatements.S_mo_72683
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

open Finset OMA.S_mo_72683

theorem OMA.solution : type_of% @OMA.S_mo_72683.main := by
  intro n x t Δ ht
  have telesc (f : ℝ → ℝ) (s : Finset (Fin n))
      (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
      f (x + ∑ i ∈ s, Δ i) - f x =
        ∑ i ∈ s, (f (jumpPathLeft x t Δ (t i) + Δ i) - f (jumpPathLeft x t Δ (t i))) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert k s hmax ih =>
      have hk : k ∉ s := fun h => lt_irrefl k (hmax k h)
      have prev (j : Fin n) (hj : j < k) : j ∈ s :=
        (mem_insert.mp (hs k (mem_insert_self _ _) j hj)).resolve_left hj.ne
      have he : univ.filter (fun j => t j < t k) = s := by
        ext j
        simp only [mem_filter, mem_univ, true_and, ht.lt_iff_lt]
        exact ⟨prev j, hmax j⟩
      have hl : jumpPathLeft x t Δ (t k) = x + ∑ j ∈ s, Δ j := by
        unfold jumpPathLeft
        rw [he]
      specialize ih (fun i hi j hj => prev j (hj.trans (hmax i hi)))
      rw [sum_insert hk, sum_insert hk, ← ih, hl, add_comm (Δ k), ← add_assoc]
      ring
  have horizon (f : ℝ → ℝ) (T : ℝ) :=
    telesc f (univ.filter (fun i => t i ≤ T)) (by
      intro i hi j hj
      exact mem_filter.mpr ⟨mem_univ _, (ht hj).le.trans (mem_filter.mp hi).2⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have he : univ.filter (fun i => t i ≤ t k) =
        insert k (univ.filter (fun i => t i < t k)) := by
      ext i
      simp [ht.le_iff_le, ht.lt_iff_lt, le_iff_eq_or_lt]
    unfold jumpPath jumpPathLeft
    rw [he, sum_insert (by simp)]
    ring
  · intro f g T
    unfold jumpPath jumpMeasureInt
    rw [horizon f T, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  · intro T
    unfold jumpPath jumpMeasureInt
    constructor
    · rw [horizon Real.exp T]
      apply sum_congr rfl
      intro i _
      rw [Real.exp_add]
      ring
    · rw [horizon Real.exp T, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [Real.exp_add]
      ring
