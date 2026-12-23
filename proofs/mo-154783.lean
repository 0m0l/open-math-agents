import OMAStatements.S_mo_154783
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154783.main) := by
  intro h
  have hd1 : deriv (fun x : ℝ => x ^ 2 + 1) = fun x => 2 * x := by
    funext x; simp
  have hd2 : deriv (fun x : ℝ => 2 * x) = fun _ => 2 := by
    funext x; simp
  have hi2 : iteratedDeriv 2 (fun x : ℝ => x ^ 2 + 1) = fun _ => 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  obtain ⟨cs, C, hC, hz, hx⟩ := h 2 (fun x : ℝ => x ^ 2 + 1) (1 / 4) le_rfl (by norm_num)
    (by fun_prop)
    (by intro x; rw [hi2]; norm_num)
    (by
      have : {x : ℝ | x ^ 2 + 1 = 0} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; positivity
      rw [this]; simp)
  have hall : ∀ z ∈ cs, z = 0 := by
    intro z hzc
    obtain ⟨j, hj, hj0⟩ := hz z hzc
    interval_cases j
    · simp at hj0; nlinarith [sq_nonneg z]
    · rw [iteratedDeriv_one, hd1] at hj0; simp at hj0; exact hj0
  have hprod : ∀ x : ℝ, (cs.map (fun z => |x - z|)).prod = |x| ^ cs.length := by
    intro x
    have : cs.map (fun z => |x - z|) = cs.map (fun _ => |x|) := by
      apply List.map_congr_left
      intro z hzc; rw [hall z hzc, sub_zero]
    rw [this, List.map_const', List.prod_replicate]
  have hnot : ∀ x : ℝ, x ≠ 0 → x ∉ cs := fun x hx0 hxc => hx0 (hall x hxc)
  rcases Nat.eq_zero_or_pos cs.length with hl | hl
  · have hC1 : (0 : ℝ) < C⁻¹ := inv_pos.mpr hC
    have := (hx C⁻¹ (hnot _ hC1.ne')).2
    rw [hprod, hl, pow_zero, mul_one, abs_of_pos (by positivity)] at this
    nlinarith [sq_nonneg (C⁻¹ - 1)]
  · set t : ℝ := min 1 C / 2 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := by rw [ht]; linarith [min_le_left 1 C]
    have htC : t ≤ C / 2 := by rw [ht]; linarith [min_le_right 1 C]
    have := (hx t (hnot _ ht0.ne')).2
    rw [hprod, abs_of_pos ht0, abs_of_pos (by positivity)] at this
    have hp : t ^ cs.length ≤ t := by
      calc t ^ cs.length ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le (by linarith) hl
        _ = t := pow_one t
    have h2 : C⁻¹ * t ^ cs.length ≤ C⁻¹ * t := mul_le_mul_of_nonneg_left hp (by positivity)
    have h3 : C⁻¹ * t ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hC]; linarith
    nlinarith [sq_nonneg t]
