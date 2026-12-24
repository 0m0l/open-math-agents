import OMAStatements.S_mo_340094
open Filter Metric Set MeasureTheory OMA.S_mo_340094
open scoped Topology

private lemma compareSpeed {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (lift : DiskLift a b r) :
    b ≤ a / r := by
  obtain ⟨f, hd, hm, eq⟩ := lift
  rw [eq, div_eq_mul_inv, mul_comm a]
  apply mul_le_mul_of_nonneg_right _ ha
  simpa only [one_div] using Complex.norm_deriv_le_div_of_mapsTo_ball hd hm hr

theorem OMA.solution : type_of% @OMA.S_mo_340094.main := by
  refine ⟨?_, ?_⟩
  · intro a b r ha hb hr left right
    exact ⟨by simpa using compareSpeed hb zero_lt_one left, compareSpeed ha hr right⟩
  intro I Y _ a b lo r newLen L R recover low old rad cases trial cont
  have converge : Tendsto (fun n i => newLen i n) atTop (𝓝 L) := by
    rw [tendsto_pi_nhds]
    intro i
    have eq : L i / R i = L i := by
      rcases (cases i).2 with h | h <;> simp [h]
    have upper := (old i).div (rad i) (cases i).1.ne'
    rw [eq] at upper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (low i) upper ?_ ?_
    · filter_upwards [trial i] with n hn using hn.2.2.2.2.1
    · filter_upwards [trial i] with n hn
      obtain ⟨hr, ha, hb, lift, _, hle⟩ := hn
      apply hle.trans
      simp only [Pi.div_apply]
      rw [← integral_div]
      apply setIntegral_mono_on hb (ha.div_const _) measurableSet_Icc
      intro t ht
      exact compareSpeed (lift t ht).1 hr (lift t ht).2
  exact ⟨converge, cont.tendsto.comp converge⟩
