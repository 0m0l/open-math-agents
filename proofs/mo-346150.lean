import OMAStatements.S_mo_346150
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346150.main) := by
  intro h
  obtain ⟨u, hu⟩ := h Set.univ isOpen_univ isConnected_univ (fun x => if x < 0 then 0 else 1)
  have hd : ∀ x ∈ Set.Icc (-1:ℝ) 1, HasDerivWithinAt (deriv u)
      ((fun x : ℝ => if x < 0 then (0:ℝ) else 1) x) (Set.Icc (-1) 1) x :=
    fun x _ => ((hu x (Set.mem_univ x)).2).hasDerivWithinAt
  have := exists_hasDerivWithinAt_eq_of_gt_of_lt (m := 1/2) (by norm_num) hd
    (by norm_num) (by norm_num)
  obtain ⟨c, -, hc⟩ := this
  simp only at hc
  split_ifs at hc <;> norm_num at hc
