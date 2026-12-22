import OMAStatements.S_mo_164812

open OMA.S_mo_164812

namespace OMA.P_mo_164812

open MeasureTheory Set

-- In `IsHilbertMetric` the term `dist x y` on the subtype is the Euclidean subtype distance.
-- A bounded distance cannot equal the cross-ratio formula near the frontier.
lemma key_false (n : ℕ) (K : Set (Point n)) (hconv : Convex ℝ K)
    (hm : MetricSpace ↥(interior K)) (h : IsHilbertMetric K hm)
    (x y : ↥(interior K)) (hxy : x ≠ y) : False := by
  obtain ⟨a, ha, b, hb, hxa, hyb, hd⟩ := h x y hxy
  have hbK : b ∈ closure K := hb.1
  have hbni : b ∉ interior K := hb.2
  have hD0 : 0 ≤ dist x.1 b := dist_nonneg
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = Real.exp (-(2 * dist x.1 b + 2)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact Real.exp_pos _
  have hε1 : ε < 1 := by
    have h0 := Real.exp_lt_exp.mpr (show -(2 * dist x.1 b + 2) < 0 by linarith)
    rw [Real.exp_zero] at h0
    rw [hεdef]; exact h0
  have h1ε : 0 < 1 - ε := by linarith
  have hne1 : (1 : ℝ) - ε ≠ 0 := ne_of_gt h1ε
  have hlogε : Real.log (1 / ε) = 2 * dist x.1 b + 2 := by
    rw [one_div, Real.log_inv, hεdef, Real.log_exp]; ring
  have hy'mem : ε • x.1 + (1 - ε) • b ∈ interior K :=
    hconv.openSegment_interior_closure_subset_interior x.2 hbK
      ⟨ε, 1 - ε, hε0, h1ε, by ring, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ↥(interior K), y'.1 = ε • x.1 + (1 - ε) • b :=
    ⟨⟨_, hy'mem⟩, rfl⟩
  have hxb : x.1 ≠ b := fun e => hbni (by rw [← e]; exact x.2)
  have hsub : x.1 - y'.1 = (1 - ε) • (x.1 - b) := by rw [hy']; module
  have hxy' : x ≠ y' := by
    intro e
    have h0 : (1 - ε) • (x.1 - b) = 0 := by rw [← hsub, e, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact hne1 h1
    · exact hxb (sub_eq_zero.mp h1)
  obtain ⟨a', ha', b', hb', hxa', hyb', hd'⟩ := h x y' hxy'
  have hd2 : dist x.1 y'.1 = (1 / 2 : ℝ) * Real.log
      ((dist x.1 b' / dist y'.1 b') * (dist y'.1 a' / dist x.1 a')) := hd'
  obtain ⟨p, q, hp, hq, hpq, hY⟩ := hyb'
  obtain ⟨p2, q2, hp2, hq2, hpq2, hX⟩ := hxa'
  have hpε : p ≤ ε := by
    by_contra hcon
    have hcon' : ε < p := not_le.mp hcon
    have e3 : p • x.1 + q • b' = ε • x.1 + (1 - ε) • b := hY.trans hy'
    have e4 : ((p - ε) • x.1 + q • b') - (1 - ε) • b =
        (p • x.1 + q • b') - (ε • x.1 + (1 - ε) • b) := by module
    have e5 : (p - ε) • x.1 + q • b' = (1 - ε) • b := by
      apply sub_eq_zero.mp
      rw [e4, e3, sub_self]
    have hbmem : b ∈ interior K := by
      apply hconv.openSegment_interior_closure_subset_interior x.2 hb'.1
      refine ⟨(p - ε) / (1 - ε), q / (1 - ε), div_pos (by linarith) h1ε, div_pos hq h1ε, ?_, ?_⟩
      · rw [← add_div, div_eq_one_iff_eq hne1]; linarith
      · rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add, e5, smul_smul,
          inv_mul_cancel₀ hne1, one_smul]
    exact hbni hbmem
  have hxb' : x.1 ≠ b' := fun e => hb'.2 (by rw [← e]; exact x.2)
  have hxa'ne : x.1 ≠ a' := fun e => ha'.2 (by rw [← e]; exact x.2)
  have hXb'pos : 0 < dist x.1 b' := dist_pos.mpr hxb'
  have hXa'pos : 0 < dist x.1 a' := dist_pos.mpr hxa'ne
  have hYb' : dist y'.1 b' = p * dist x.1 b' := by
    have hq' : q = 1 - p := by linarith
    have e : y'.1 - b' = p • (x.1 - b') := by
      rw [← hY, hq']; module
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  have hXa' : dist x.1 a' = q2 * dist y'.1 a' := by
    have hp2' : p2 = 1 - q2 := by linarith
    have e : x.1 - a' = q2 • (y'.1 - a') := by
      rw [← hX, hp2']; module
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hq2]
  have hYb'pos : 0 < dist y'.1 b' := by rw [hYb']; exact mul_pos hp hXb'pos
  have hYa'nn : 0 ≤ dist y'.1 a' := dist_nonneg
  have h1 : 1 / ε ≤ dist x.1 b' / dist y'.1 b' := by
    rw [div_le_div_iff₀ hε0 hYb'pos, hYb']
    nlinarith [hXb'pos, hpε]
  have h2 : 1 ≤ dist y'.1 a' / dist x.1 a' := by
    rw [le_div_iff₀ hXa'pos, hXa']
    nlinarith [hYa'nn, hq2, hp2]
  have hεinv : 0 < 1 / ε := one_div_pos.mpr hε0
  have hP : 1 / ε ≤ (dist x.1 b' / dist y'.1 b') * (dist y'.1 a' / dist x.1 a') := by
    calc 1 / ε = 1 / ε * 1 := (mul_one _).symm
      _ ≤ (dist x.1 b' / dist y'.1 b') * (dist y'.1 a' / dist x.1 a') :=
        mul_le_mul h1 h2 zero_le_one (le_trans hεinv.le h1)
  have hlog : 2 * dist x.1 b + 2 ≤
      Real.log ((dist x.1 b' / dist y'.1 b') * (dist y'.1 a' / dist x.1 a')) := by
    rw [← hlogε]
    exact Real.log_le_log hεinv hP
  have hdXY : dist x.1 y'.1 = (1 - ε) * dist x.1 b := by
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos h1ε]
  rw [hdXY] at hd2
  have h3 : 0 ≤ ε * dist x.1 b := mul_nonneg hε0.le hD0
  linarith

lemma sub_case {α : Type*} {m : MeasurableSpace α} (μ : Measure α) (hsub : ∀ x y : α, x = y)
    (B S : Set α) (ν : ENNReal) (hν : 0 < ν) (hB : μ B = ν) : μ S ≤ ν := by
  have hne : B.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, measure_empty] at hB
    exact hν.ne' hB.symm
  obtain ⟨w, hw⟩ := hne
  rw [← hB]
  exact measure_mono (fun z _ => by rw [hsub z w]; exact hw)

end OMA.P_mo_164812

theorem OMA.solution : type_of% @OMA.S_mo_164812.main := by
  intro n K hK hconv hne hm hH
  by_cases hsub : ∀ x y : ↥(interior K), x = y
  · intro c₁ c₂ r₁ r₂ ν hν0 hνtop B₁ B₂ μ h1 h2
    exact OMA.P_mo_164812.sub_case μ hsub B₁ _ ν hν0 h1
  · exfalso
    obtain ⟨x, hx⟩ := not_forall.mp hsub
    obtain ⟨y, hxy⟩ := not_forall.mp hx
    exact OMA.P_mo_164812.key_false n K hconv hm hH x y hxy
