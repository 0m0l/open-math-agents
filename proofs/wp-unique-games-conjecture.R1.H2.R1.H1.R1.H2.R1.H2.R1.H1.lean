import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_wp_unique_games_conjecture

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h
  intro Mat mb frac trans ε δ hε hε2 hδ hδ2
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hε hδ)
  have hm3 : 1 / ((m : ℝ) + 3) ≤ min ε δ := by
    refine le_trans ?_ hm.le
    apply one_div_le_one_div_of_le (by positivity); linarith
  obtain ⟨r, hr⟩ := h m
  refine ⟨1 / ((r : ℚ) + 1), by positivity, ?_⟩
  intro q s hq hs c
  have hcard : q = 2 ^ s := by
    have := Fintype.card_congr c
    simpa using this
  subst hcard
  obtain ⟨k, g, hpoly, hg⟩ := hr s hs c
  refine ⟨k, g, hpoly, fun z => ⟨fun ⟨a, ha⟩ => ?_, fun hall => ?_⟩⟩
  · obtain ⟨b, hb⟩ := (hg z).1 ⟨a, by push_cast at ha; exact ha⟩
    exact ⟨b, le_trans (by linarith [min_le_right ε δ]) hb⟩
  · intro a
    exact le_trans ((hg z).2 hall a) (le_trans hm3 (min_le_left ε δ))
