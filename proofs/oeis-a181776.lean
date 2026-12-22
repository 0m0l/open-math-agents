import OMAStatements.S_oeis_a181776

open OMA.S_oeis_a181776

namespace OMA.P_oeis_a181776
open Filter

lemma carm_le (m : ℕ) : carmichael m ≤ m := by
  unfold carmichael
  split_ifs with h
  · simp
  · have : NeZero m := ⟨h⟩
    calc Monoid.exponent (ZMod m)ˣ ≤ Fintype.card (ZMod m)ˣ :=
          Nat.le_of_dvd Fintype.card_pos Group.exponent_dvd_card
      _ = m.totient := ZMod.card_units_eq_totient m
      _ ≤ m := Nat.totient_le m

lemma exists_large (s : Set ℕ)
    (hs : Tendsto (fun N : ℕ => (countBelow s N : ℝ) / N) atTop (nhds 1)) (K : ℕ) :
    ∃ n ∈ s, K ≤ n := by
  by_contra hne
  push Not at hne
  have hle : ∀ N : ℕ, countBelow s N ≤ K := by
    intro N
    classical
    unfold countBelow
    calc ((Finset.range N).filter (· ∈ s)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          simpa using hne x hx.2
      _ = K := Finset.card_range K
  have h0 : Tendsto (fun N : ℕ => (countBelow s N : ℝ) / N) atTop (nhds 0) := by
    apply squeeze_zero (fun N => by positivity) (fun N => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hle N
  have := tendsto_nhds_unique hs h0
  norm_num at this

end OMA.P_oeis_a181776

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181776.main) := by
  rintro ⟨s, ε, hs, hε, h⟩
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  have hlll := Real.tendsto_log_atTop.comp hll
  have e1 : ∀ᶠ n : ℕ in atTop, -1/2 < ε n :=
    hε.eventually (lt_mem_nhds (by norm_num))
  have e2 := hll.eventually_gt_atTop 0
  have e3 := hlll.eventually_gt_atTop 0
  have e4 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  obtain ⟨K, hK⟩ := eventually_atTop.mp (((e1.and e2).and e3).and e4)
  obtain ⟨n, hn, hKn⟩ := OMA.P_oeis_a181776.exists_large s hs K
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hK n hKn
  simp only [Function.comp] at h2 h3
  have hx : 0 < (1 + ε n) * (Real.log (Real.log n)) ^ 2 * Real.log (Real.log (Real.log n)) := by
    have : 0 < 1 + ε n := by linarith
    positivity
  have hexp : 1 < Real.exp ((1 + ε n) * (Real.log (Real.log n)) ^ 2
      * Real.log (Real.log (Real.log n))) := Real.one_lt_exp_iff.mpr hx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h4
  have hle : (carmichael (carmichael n) : ℝ) ≤ n := by
    exact_mod_cast (OMA.P_oeis_a181776.carm_le _).trans (OMA.P_oeis_a181776.carm_le n)
  have := h n hn
  nlinarith
