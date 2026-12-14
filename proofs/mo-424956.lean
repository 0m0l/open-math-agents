import OMAStatements.S_mo_424956
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_424956.main := by
  intro ε hε hε2 n l u hw h
  let S : ℝ → ℝ → ℝ := fun t x => if t ≤ x then 1 else 0
  have hk : ∀ t : ℝ, ∃ k, ∀ x, l k x ≤ S t x ∧ S t x ≤ u k x := by
    intro t
    apply h
    · intro x y hxy
      simp only [S]
      split_ifs with h1 h2 <;> first | (exact absurd (le_trans h1 hxy) h2) | norm_num
    · intro x
      by_cases hx : t ≤ x
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have : t ≤ y := le_trans hx hy
        simp [S, hx, this]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hx))] with y hy
        have : ¬ t ≤ y := not_le.2 hy
        simp [S, hx, this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot t] with y hy
      have : ¬ t ≤ y := not_le.2 hy
      simp [S, this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with y hy
      simp [S, hy]
  choose k hk using hk
  have key : ∀ s t : ℝ, s < t → k s ≠ k t := by
    intro s t hst he
    have h1 := (hk s s).2
    have h2 := (hk t s).1
    simp only [S, le_refl, if_true, not_le.2 hst, if_false] at h1 h2
    rw [he] at h1
    have := hw (k t) s
    rw [abs_le] at this
    linarith
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => k (i : ℕ)) (by simp)
  have hij' : ((i : ℕ) : ℝ) ≠ ((j : ℕ) : ℝ) := by
    intro e; exact hij (Fin.ext (by exact_mod_cast e))
  rcases lt_or_gt_of_ne hij' with hl | hl
  · exact key _ _ hl he
  · exact key _ _ hl he.symm
