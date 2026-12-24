import OMAStatements.S_mo_489709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489709.main := by
  intro X _ k hk u hu D hD
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, by simp, fun _ => 0, fun x y _ => by fin_cases x; fin_cases y; rfl,
      fun x y => ?_⟩
    fin_cases x; fin_cases y; simp
  · have key : ∀ x y : Fin (n + 1),
        dist (u x) (u y) = dist (fun j : Fin n => dist (u x) (u j.succ))
          (fun j : Fin n => dist (u y) (u j.succ)) := by
      intro x y
      apply le_antisymm
      · by_cases hxy : x = y
        · subst hxy; simp
        · by_cases hy : y = 0
          · have hx : x ≠ 0 := fun h => hxy (h.trans hy.symm)
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hx
            refine le_trans ?_ (dist_le_pi_dist _ _ j)
            rw [Real.dist_eq, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_comm]
          · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy
            refine le_trans ?_ (dist_le_pi_dist _ _ j)
            rw [Real.dist_eq, dist_self, sub_zero, abs_of_nonneg dist_nonneg]
      · refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
        rw [Real.dist_eq]
        exact abs_dist_sub_le _ _ _
    refine ⟨n, hn, by omega, fun x j => dist (u x) (u j.succ), ?_, fun x y => ⟨(key x y).le, ?_⟩⟩
    · intro x y hxy
      by_contra hne
      have h1 := key x y
      simp only at hxy
      rw [hxy, dist_self] at h1
      exact hne (hu (dist_eq_zero.mp h1))
    · rw [← key x y]
      nlinarith [dist_nonneg (x := u x) (y := u y)]
