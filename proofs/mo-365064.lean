import OMAStatements.S_mo_365064

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  classical
  intro X Y _ _ adj w wY _ hn hz hx hy hY
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective adj).1
  intro A
  let N : Finset Y := univ.filter (fun y => ∃ x ∈ A, adj x y)
  have hsum (x : X) (hxA : x ∈ A) : ∑ y ∈ N, w x y = 1 := by
    rw [← hx x]
    apply sum_subset (subset_univ N)
    intro y _ hyN
    exact hz x y fun ha => hyN (mem_filter.2 ⟨mem_univ _, x, hxA, ha⟩)
  have hbound (y : Y) : ∑ x ∈ A, w x y ≤ 1 := by
    calc
      _ ≤ ∑ x, w x y := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => hn x y)
      _ ≤ 1 := hy y ▸ hY
  have hcard : (A.card : ℝ) ≤ N.card := calc
    (A.card : ℝ) = ∑ x ∈ A, (1 : ℝ) := by simp
    _ = ∑ x ∈ A, ∑ y ∈ N, w x y := sum_congr rfl (fun x hxA => (hsum x hxA).symm)
    _ = ∑ y ∈ N, ∑ x ∈ A, w x y := sum_comm
    _ ≤ ∑ y ∈ N, (1 : ℝ) := sum_le_sum fun y _ => hbound y
    _ = N.card := by simp
  exact_mod_cast hcard
