import OMAStatements.S_mo_368066
import Mathlib

namespace OMA.P_mo_368066

open Filter Topology

variable {F Ω : Type*} [Field F] [NormedField Ω]

/-- The i-th coefficient read off from any Laurent series that is closer to x than 2^(-i). -/
noncomputable def co (e : LaurentSeries F →+* Ω) (x : Ω) (i : ℤ) : F :=
  open Classical in
  if h : ∃ f : LaurentSeries F, ‖x - e f‖ < (2 : ℝ) ^ (-i) then (Classical.choose h).coeff i else 0

section
variable (e : LaurentSeries F →+* Ω)
  (hu : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
  (H : ∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔ ∀ i : ℤ, i ≤ m → f.coeff i = 0)
include hu

omit [Field F] in
lemma norm_sub_le_max (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := hu a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at this

include H

lemma co_wd (x : Ω) (i : ℤ) (f : LaurentSeries F) (hf : ‖x - e f‖ < (2 : ℝ) ^ (-i)) :
    co e x i = f.coeff i := by
  have h : ∃ f : LaurentSeries F, ‖x - e f‖ < (2 : ℝ) ^ (-i) := ⟨f, hf⟩
  have hg := Classical.choose_spec h
  have e1 : co e x i = (Classical.choose h).coeff i := by
    unfold co
    rw [dif_pos h]
  rw [e1]
  set g := Classical.choose h
  have h2 : ‖e (g - f)‖ < (2 : ℝ) ^ (-i) := by
    have e2 : e (g - f) = (x - e f) - (x - e g) := by rw [map_sub]; ring
    rw [e2]
    exact lt_of_le_of_lt (norm_sub_le_max hu _ _) (max_lt hf hg)
  have h3 := (H (g - f) i).1 h2 i le_rfl
  rw [HahnSeries.coeff_sub] at h3
  exact sub_eq_zero.1 h3

lemma co_e (f : LaurentSeries F) (i : ℤ) : co e (e f) i = f.coeff i := by
  apply co_wd e hu H
  rw [sub_self, norm_zero]
  positivity

lemma co_low (x : Ω) (i : ℤ) (hx : ‖x‖ < (2 : ℝ) ^ (-i)) : co e x i = 0 := by
  have := co_wd e hu H x i 0 (by rwa [map_zero, sub_zero])
  rw [this]
  rfl

lemma co_near_aux (x x' : Ω) (i : ℤ) (hx : ‖x - x'‖ < (2 : ℝ) ^ (-i))
    (h : ∃ f : LaurentSeries F, ‖x - e f‖ < (2 : ℝ) ^ (-i)) : co e x' i = co e x i := by
  obtain ⟨f, hf⟩ := h
  rw [co_wd e hu H x i f hf]
  apply co_wd e hu H
  have e2 : x' - e f = (x - e f) - (x - x') := by ring
  rw [e2]
  exact lt_of_le_of_lt (norm_sub_le_max hu _ _) (max_lt hf hx)

lemma co_near (x x' : Ω) (i : ℤ) (hx : ‖x - x'‖ < (2 : ℝ) ^ (-i)) : co e x' i = co e x i := by
  by_cases h : ∃ f : LaurentSeries F, ‖x - e f‖ < (2 : ℝ) ^ (-i)
  · exact co_near_aux e hu H x x' i hx h
  · by_cases h' : ∃ f : LaurentSeries F, ‖x' - e f‖ < (2 : ℝ) ^ (-i)
    · have hx' : ‖x' - x‖ < (2 : ℝ) ^ (-i) := by rwa [norm_sub_rev]
      exact (co_near_aux e hu H x' x i hx' h').symm
    · unfold co
      rw [dif_neg h, dif_neg h']

end

lemma exists_low (x : Ω) : ∃ L : ℤ, ∀ i < L, ‖x‖ < (2 : ℝ) ^ (-i) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two : (1 : ℝ) < 2)
  refine ⟨-(n : ℤ), fun i hi => lt_of_lt_of_le hn ?_⟩
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ one_le_two (by omega)

lemma norm_const [Fintype F] (e : LaurentSeries F →+* Ω) (a : F) :
    ‖e (algebraMap F (LaurentSeries F) a)‖ ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have h1 : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
    have h2 : ‖e (algebraMap F (LaurentSeries F) a)‖ ^ (Fintype.card F - 1) = 1 := by
      rw [← norm_pow, ← map_pow, ← map_pow, h1, map_one, map_one, norm_one]
    have h3 : Fintype.card F - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := F)
      omega
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) h3).1 h2).le

/-- the terms of the series -/
noncomputable def tm (e : LaurentSeries F →+* Ω) (x y : Ω) (i : ℤ) : Ω :=
  e (algebraMap F (LaurentSeries F) (co e x i)) * y ^ (-i)

lemma tm_le [Fintype F] (e : LaurentSeries F →+* Ω) (x y : Ω) (r : ℝ) (hr : 0 < r)
    (hy : r < ‖y‖) (k : ℕ) : ‖tm e x y k‖ ≤ r⁻¹ ^ k := by
  unfold tm
  rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow]
  have h1 := norm_const e (co e x k)
  have h2 : ‖y‖⁻¹ ^ k ≤ r⁻¹ ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ hr hy.le
  have h3 : 0 ≤ ‖y‖⁻¹ ^ k := by positivity
  calc _ ≤ 1 * ‖y‖⁻¹ ^ k := mul_le_mul_of_nonneg_right h1 h3
    _ = ‖y‖⁻¹ ^ k := one_mul _
    _ ≤ _ := h2

lemma summable_aux [CompleteSpace Ω] (hu : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (t : ℤ → Ω) (L : ℤ)
    (h0 : ∀ i < L, t i = 0) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ k : ℕ, ‖t k‖ ≤ q ^ k) : Summable t := by
  haveI : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hu
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hq1
  rw [eventually_cofinite]
  apply (Finset.Icc L (n : ℤ)).finite_toSet.subset
  intro i hi
  simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hi
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hcon
  by_cases h1 : i < L
  · rw [h0 i h1, norm_zero] at hi
    linarith
  · have h2 : (n : ℤ) < i := by omega
    lift i to ℕ using (by omega)
    have h3 : n ≤ i := by omega
    have := hb i
    have h4 : q ^ i ≤ q ^ n := pow_le_pow_of_le_one hq0 hq1.le h3
    linarith

end OMA.P_mo_368066

open OMA.P_mo_368066 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_368066.main := by
  intro F Ω _ _ _ _ j _ hu e H
  haveI : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hu
  refine ⟨fun p => ∑' i : ℤ, tm e p.1 (p.2 : Ω) i, ?_, ?_⟩
  swap
  · intro f g hg
    apply tsum_congr
    intro i
    simp only [tm]
    rw [co_e e hu H]
  -- summability at every point
  have hsum : ∀ p : Ω × {y : Ω // 1 < ‖y‖}, Summable (tm e p.1 (p.2 : Ω)) := by
    intro p
    obtain ⟨L, hL⟩ := exists_low p.1
    obtain ⟨r, hr1, hr2⟩ := exists_between p.2.2
    have hr0 : (0 : ℝ) < r := by linarith
    refine summable_aux hu _ L ?_ r⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hr1) ?_
    · intro i hi
      simp only [tm]
      rw [co_low e hu H _ _ (hL i hi)]
      simp
    · intro k
      exact tm_le e _ _ r hr0 hr2 k
  rw [continuous_iff_continuousAt]
  intro p0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, hL⟩ := exists_low p0.1
  obtain ⟨r, hr1, hr2⟩ := exists_between p0.2.2
  have hr0 : (0 : ℝ) < r := by linarith
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hq0 : (0 : ℝ) ≤ r⁻¹ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) hq1
  have hy0 : (p0.2 : Ω) ≠ 0 := by
    intro h
    have := p0.2.2
    rw [h, norm_zero] at this
    linarith
  have E1 : ∀ᶠ p : Ω × {y : Ω // 1 < ‖y‖} in 𝓝 p0, dist p.1 p0.1 < (2 : ℝ) ^ (-(n : ℤ)) :=
    Metric.tendsto_nhds.1 (continuous_fst.tendsto p0) _ (by positivity)
  have E2 : ∀ᶠ p : Ω × {y : Ω // 1 < ‖y‖} in 𝓝 p0, r < ‖(p.2 : Ω)‖ := by
    have hc : Continuous fun p : Ω × {y : Ω // 1 < ‖y‖} => ‖(p.2 : Ω)‖ :=
      (continuous_subtype_val.comp continuous_snd).norm
    exact (isOpen_lt continuous_const hc).mem_nhds hr2
  have E3 : ∀ᶠ p : Ω × {y : Ω // 1 < ‖y‖} in 𝓝 p0, ∀ i ∈ Finset.Icc L (n : ℤ),
      dist ((p.2 : Ω) ^ (-i)) ((p0.2 : Ω) ^ (-i)) < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have hc : Tendsto (fun p : Ω × {y : Ω // 1 < ‖y‖} => (p.2 : Ω) ^ (-i)) (𝓝 p0)
        (𝓝 ((p0.2 : Ω) ^ (-i))) :=
      (continuousAt_zpow₀ (p0.2 : Ω) (-i) (Or.inl hy0)).tendsto.comp
        ((continuous_subtype_val.comp continuous_snd).tendsto p0)
    exact Metric.tendsto_nhds.1 hc _ (half_pos hε)
  filter_upwards [E1, E2, E3] with p h1 h2 h3
  rw [dist_eq_norm, ← (hsum p).tsum_sub (hsum p0)]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le ?_)
    (half_lt_self hε)
  intro i
  by_cases hi : i ≤ (n : ℤ)
  · have hco : co e p.1 i = co e p0.1 i := by
      apply co_near e hu H
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le h1 (zpow_le_zpow_right₀ one_le_two (by omega))
    by_cases hiL : i < L
    · simp only [tm]
      rw [hco, co_low e hu H _ _ (hL i hiL)]
      simp [(half_pos hε).le]
    · have h4 := h3 i (Finset.mem_Icc.2 ⟨by omega, hi⟩)
      simp only [tm]
      rw [hco, ← mul_sub, norm_mul]
      rw [dist_eq_norm] at h4
      have h5 := norm_const e (co e p0.1 i)
      calc _ ≤ 1 * ‖(p.2 : Ω) ^ (-i) - (p0.2 : Ω) ^ (-i)‖ :=
            mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
        _ ≤ ε / 2 := by rw [one_mul]; exact h4.le
  · have hi' : (n : ℤ) < i := by omega
    lift i to ℕ using (by omega)
    have h4 : n ≤ i := by omega
    have h5 : r⁻¹ ^ i ≤ r⁻¹ ^ n := pow_le_pow_of_le_one hq0 hq1.le h4
    have a1 := tm_le e p.1 (p.2 : Ω) r hr0 h2 i
    have a2 := tm_le e p0.1 (p0.2 : Ω) r hr0 hr2 i
    refine le_trans (norm_sub_le_max hu _ _) (max_le ?_ ?_) <;> linarith
