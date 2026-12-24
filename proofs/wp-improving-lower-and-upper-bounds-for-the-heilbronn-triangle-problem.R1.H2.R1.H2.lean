import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1

open OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

private lemma unitAreaBound {p q r : Fin 2 → ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (hr : r ∈ unitSquare) :
    triArea p q r ≤ 1 := by
  have diff {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      |x - y| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have product {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ha (abs_nonneg _) hb
  unfold triArea
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (abs_sub _ _).trans
  exact (add_le_add (product (diff hq.1 hp.1) (diff hr.2 hp.2))
    (product (diff hq.2 hp.2) (diff hr.1 hp.1))).trans (by norm_num)

theorem OMA.solution :
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1.H2 := by
  refine ⟨3, ?_⟩
  intro a b ha hab
  rw [delta, if_pos (ha.trans hab), delta, if_pos ha]
  refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ h => h.1)
  rintro area ⟨h0, S, hS, hsq, htri⟩
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro u ⟨_, U, hU, hunit, harea⟩
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < U.card by omega)
    exact (harea p hp q hq r hr hpq hqr hpr).trans
      (unitAreaBound (hunit p hp) (hunit q hq) (hunit r hr))
  · obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show a ≤ S.card by omega)
    exact ⟨h0, T, hcard, fun p hp => hsq p (hT hp),
      fun p hp q hq r hr => htri p (hT hp) q (hT hq) r (hT hr)⟩
