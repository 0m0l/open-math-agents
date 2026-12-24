import OMAStatements.S_mo_446265

-- Previous proof credited @mjkang-estrella (#177783); shortened by @cgaray using Claude Code.

theorem OMA.solution : type_of% @OMA.S_mo_446265.main := by
  refine ⟨fun G _ h => ?_, fun G _ h => ?_⟩
  · obtain ⟨g, k, hg, hk, hgk⟩ := h 1 1 2 one_pos one_pos two_pos
    simp_all
  · have hnc : ∃ a b : G, a * b ≠ b * a := by
      by_contra! hc
      obtain ⟨g, k, hg, hk, hgk⟩ := h 2 2 3 (by simp) (by simp) (by simp)
      have := orderOf_dvd_of_pow_eq_one (x := g * k) (n := 2) (by
        rw [Commute.mul_pow (hc g k), orderOf_dvd_iff_pow_eq_one.1 hg.dvd,
          orderOf_dvd_iff_pow_eq_one.1 hk.dvd, one_mul])
      norm_num [hgk] at this
    refine ⟨not_finite_iff_infinite.1 fun _ => ?_, fun _ => ?_, hnc⟩
    · have := Nat.card_pos (α := G)
      obtain ⟨g, -, hg, -⟩ := h (Nat.card G + 1) 2 2 (by omega) (by simp) (by simp)
      have := orderOf_le_card (x := g)
      omega
    · obtain ⟨a, b, hab⟩ := hnc
      exact hab (IsCyclic.commGroup.mul_comm a b)
