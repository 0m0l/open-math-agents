import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1

/-! The Hecke recurrence gives the distribution identity after unit-root stabilization. -/

-- Credit: @joce

open scoped BigOperators

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1.H1 := by
  intro p k A s β hperiod hhecke hroot
  dsimp only
  intro n a
  have hdvd (b : Fin p) : p ∣ a + p ^ (n + 1) * b.val ↔ p ∣ a :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero n)) b.val)).symm
  by_cases ha : p ∣ a
  · simp [hdvd, ha]
  · simp only [hdvd, ha, if_false]
    have hcast := congrArg (Int.castRingHom (ZMod (p ^ k))) (hhecke n a)
    rw [map_sum, map_sub, map_mul] at hcast
    change (∑ b : Fin p, (s (n + 2) (a + p ^ (n + 1) * b.val) : ZMod (p ^ k))) =
      (A : ZMod (p ^ k)) * (s (n + 1) a : ZMod (p ^ k)) - (s n a : ZMod (p ^ k)) at hcast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcast]
    simp_rw [hperiod (n + 1) a]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    linear_combination -(β ^ n * β * (s (n + 1) a : ZMod (p ^ k))) * hroot
