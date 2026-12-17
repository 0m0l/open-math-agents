import OMAStatements.S_mo_369109

open Filter Set OMA.S_mo_369109
open scoped Topology

namespace OMA.P_mo_369109

private lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * |(a - b) / 2| * 1 := by gcongr
    _ = |a - b| := by
      rw [mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring

private lemma g_mono {lam : ℝ} (hlam : 1 < lam) :
    Monotone (fun x : ℝ => lam ^ 2 * x - Real.sin x) := by
  intro a b hab
  have h1 : Real.sin b - Real.sin a ≤ b - a := by
    have h := abs_sin_sub_sin_le b a
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact le_trans (le_abs_self _) h
  have hlam2 : 1 ≤ lam ^ 2 := by nlinarith
  nlinarith

private lemma g_sub_ge {lam r : ℝ} (hlam : 1 < lam) (hr : 0 ≤ r) {x y : ℝ}
    (hxy : -r ≤ y - x) :
    -(lam ^ 2 + 1) * r ≤ (lam ^ 2 * y - Real.sin y) - (lam ^ 2 * x - Real.sin x) := by
  have hy : x - r ≤ y := by linarith
  have hmono : lam ^ 2 * (x - r) - Real.sin (x - r) ≤ lam ^ 2 * y - Real.sin y :=
    g_mono hlam hy
  have hsin : |Real.sin x - Real.sin (x - r)| ≤ r := by
    have h := abs_sin_sub_sin_le x (x - r)
    have hsub : x - (x - r) = r := by ring
    rw [hsub, abs_of_nonneg hr] at h
    exact h
  have hsin' : -r ≤ Real.sin x - Real.sin (x - r) := neg_le_of_abs_le hsin
  nlinarith

private lemma hasDerivAt_pos_imp_lt_left {f : ℝ → ℝ} {d s : ℝ}
    (hf : HasDerivAt f d s) (hd : 0 < d) :
    ∃ δ > 0, ∀ t, s - δ < t → t < s → f t < f s := by
  have hslope : Tendsto (slope f s) (𝓝[≠] s) (𝓝 d) := hf.tendsto_slope
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨δ, hδ, h⟩ := hslope (d / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht1 ht2 => ?_⟩
  have hne : t ≠ s := ne_of_lt ht2
  have hdist : dist t s < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht2)]
    linarith
  have hval := h hne hdist
  rw [Real.dist_eq, slope_def_field, div_eq_inv_mul] at hval
  have hpos : 0 < (t - s)⁻¹ * (f t - f s) := by
    have := (abs_lt.mp hval).1
    linarith
  have hts : t - s < 0 := sub_neg.mpr ht2
  have hinv : (t - s)⁻¹ < 0 := inv_lt_zero.mpr hts
  have hft : f t - f s < 0 := by
    by_contra hc
    push_neg at hc
    have : (t - s)⁻¹ * (f t - f s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hinv) hc
    linarith
  linarith

private lemma comparison {lam t0 : ℝ} (hlam : 1 < lam)
    {u1 w1 u2 w2 w1' w2' : ℝ → ℝ}
    (hu1 : ∀ t ≥ t0, HasDerivAt u1 (w1 t - lam * u1 t) t)
    (hu2 : ∀ t ≥ t0, HasDerivAt u2 (w2 t - lam * u2 t) t)
    (hw1 : ∀ t ≥ t0, HasDerivAt w1 (w1' t) t)
    (hw2 : ∀ t ≥ t0, HasDerivAt w2 (w2' t) t)
    (hineq : ∀ t ≥ t0,
      -lam * (w2 t - w1 t) + ((lam ^ 2 * u2 t - Real.sin (u2 t)) - (lam ^ 2 * u1 t - Real.sin (u1 t)))
        ≤ w2' t - w1' t)
    (hinit_u : u1 t0 ≤ u2 t0) (hinit_w : w1 t0 ≤ w2 t0) :
    ∀ t ≥ t0, u1 t ≤ u2 t ∧ w1 t ≤ w2 t := by
  intro t1 ht1
  rcases eq_or_lt_of_le ht1 with rfl | ht01
  · exact ⟨hinit_u, hinit_w⟩
  set M : ℝ := lam ^ 2 + 2 with hM_def
  have hM_pos : 0 < M := by positivity
  have h_eps : ∀ ε > 0, ∀ t ∈ Icc t0 t1,
      0 < (u2 t - u1 t) + ε * Real.exp (M * (t - t0)) ∧
      0 < (w2 t - w1 t) + ε * Real.exp (M * (t - t0)) := by
    intro ε hε
    set P : ℝ → ℝ := fun t => (u2 t - u1 t) + ε * Real.exp (M * (t - t0))
    set Q : ℝ → ℝ := fun t => (w2 t - w1 t) + ε * Real.exp (M * (t - t0))
    have hP_deriv : ∀ t ≥ t0, HasDerivAt P
        ((w2 t - lam * u2 t) - (w1 t - lam * u1 t) + ε * (Real.exp (M * (t - t0)) * M)) t := by
      intro t ht
      have hexp : HasDerivAt (fun s => ε * Real.exp (M * (s - t0)))
          (ε * (Real.exp (M * (t - t0)) * M)) t := by
        have hlin : HasDerivAt (fun s => M * (s - t0)) M t := by
          simpa using ((hasDerivAt_id t).sub_const t0).const_mul M
        exact (hlin.exp).const_mul ε
      exact ((hu2 t ht).sub (hu1 t ht)).add hexp
    have hQ_deriv : ∀ t ≥ t0, HasDerivAt Q
        ((w2' t - w1' t) + ε * (Real.exp (M * (t - t0)) * M)) t := by
      intro t ht
      have hexp : HasDerivAt (fun s => ε * Real.exp (M * (s - t0)))
          (ε * (Real.exp (M * (t - t0)) * M)) t := by
        have hlin : HasDerivAt (fun s => M * (s - t0)) M t := by
          simpa using ((hasDerivAt_id t).sub_const t0).const_mul M
        exact (hlin.exp).const_mul ε
      exact ((hw2 t ht).sub (hw1 t ht)).add hexp
    have hP_cont : ContinuousOn P (Icc t0 t1) :=
      fun t ht => (hP_deriv t ht.1).continuousAt.continuousWithinAt
    have hQ_cont : ContinuousOn Q (Icc t0 t1) :=
      fun t ht => (hQ_deriv t ht.1).continuousAt.continuousWithinAt
    by_contra hnot
    push_neg at hnot
    set S : Set ℝ := {t ∈ Icc t0 t1 | P t ≤ 0 ∨ Q t ≤ 0}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hbad⟩ := hnot
      by_cases hPt : 0 < P t
      · exact ⟨t, ht, Or.inr (hbad hPt)⟩
      · push_neg at hPt
        exact ⟨t, ht, Or.inl hPt⟩
    have hS_closed_in : IsClosed S := by
      have h1 : S = (Icc t0 t1 ∩ P ⁻¹' Iic 0) ∪ (Icc t0 t1 ∩ Q ⁻¹' Iic 0) := by
        ext t; simp [S, and_or_left]
      rw [h1]
      exact (hP_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
            (hQ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed_in (fun t ht => ht.1)
    obtain ⟨s, hs_mem, hs_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
    have hs_ge : t0 ≤ s := hs_mem.1.1
    have hs_le : s ≤ t1 := hs_mem.1.2
    have hP0 : 0 < P t0 := by
      simp only [P, sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith
    have hQ0 : 0 < Q t0 := by
      simp only [Q, sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith
    have hs_gt : t0 < s := by
      rcases eq_or_lt_of_le hs_ge with rfl | hlt
      · rcases hs_mem.2 with h1 | h2 <;> linarith
      · exact hlt
    have h_before : ∀ t ∈ Ico t0 s, 0 < P t ∧ 0 < Q t := by
      intro t ht
      have hnotS : t ∉ S := fun htS => not_le_of_gt ht.2 (hs_min htS)
      have ht_icc : t ∈ Icc t0 t1 := ⟨ht.1, le_trans (le_of_lt ht.2) hs_le⟩
      simp only [S, mem_setOf_eq, not_and, not_or, not_le] at hnotS
      exact hnotS ht_icc
    have hPs_nonneg : 0 ≤ P s := by
      have hlim : Tendsto P (𝓝[<] s) (𝓝 (P s)) :=
        (hP_deriv s hs_ge).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] s, 0 ≤ P t := by
        filter_upwards [Ioo_mem_nhdsLT hs_gt] with t ht
        exact le_of_lt (h_before t ⟨le_of_lt ht.1, ht.2⟩).1
      exact ge_of_tendsto hlim hev
    have hQs_nonneg : 0 ≤ Q s := by
      have hlim : Tendsto Q (𝓝[<] s) (𝓝 (Q s)) :=
        (hQ_deriv s hs_ge).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] s, 0 ≤ Q t := by
        filter_upwards [Ioo_mem_nhdsLT hs_gt] with t ht
        exact le_of_lt (h_before t ⟨le_of_lt ht.1, ht.2⟩).2
      exact ge_of_tendsto hlim hev
    set r : ℝ := ε * Real.exp (M * (s - t0)) with hr_def
    have hr_pos : 0 < r := mul_pos hε (Real.exp_pos _)
    rcases hs_mem.2 with hPs_le | hQs_le
    · have hPs_eq : P s = 0 := le_antisymm hPs_le hPs_nonneg
      have hu_eq : u2 s - u1 s = -r := by linarith [hPs_eq]
      have hw_ge : -r ≤ w2 s - w1 s := by linarith [hQs_nonneg]
      have hd_pos : 0 < (w2 s - lam * u2 s) - (w1 s - lam * u1 s) + ε * (Real.exp (M * (s - t0)) * M) := by
        have hrew : (w2 s - lam * u2 s) - (w1 s - lam * u1 s) + ε * (Real.exp (M * (s - t0)) * M) =
            (w2 s - w1 s) - lam * (u2 s - u1 s) + M * r := by
          rw [hr_def]; ring
        rw [hrew, hu_eq]
        nlinarith
      obtain ⟨δ, hδ, hlt⟩ := hasDerivAt_pos_imp_lt_left (hP_deriv s hs_ge) hd_pos
      set t := max t0 (s - δ / 2)
      have ht_ge : t0 ≤ t := le_max_left _ _
      have ht_lt : t < s := max_lt hs_gt (by linarith)
      have ht_gt : s - δ < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hPt_lt : P t < 0 := by rw [← hPs_eq]; exact hlt t ht_gt ht_lt
      linarith [(h_before t ⟨ht_ge, ht_lt⟩).1]
    · have hQs_eq : Q s = 0 := le_antisymm hQs_le hQs_nonneg
      have hw_eq : w2 s - w1 s = -r := by linarith [hQs_eq]
      have hu_ge : -r ≤ u2 s - u1 s := by linarith [hPs_nonneg]
      have hg := g_sub_ge hlam (le_of_lt hr_pos) hu_ge
      have hi := hineq s hs_ge
      have hd_pos : 0 < (w2' s - w1' s) + ε * (Real.exp (M * (s - t0)) * M) := by
        have hmr : ε * (Real.exp (M * (s - t0)) * M) = M * r := by rw [hr_def]; ring
        rw [hmr]
        nlinarith [hM_def]
      obtain ⟨δ, hδ, hlt⟩ := hasDerivAt_pos_imp_lt_left (hQ_deriv s hs_ge) hd_pos
      set t := max t0 (s - δ / 2)
      have ht_ge : t0 ≤ t := le_max_left _ _
      have ht_lt : t < s := max_lt hs_gt (by linarith)
      have ht_gt : s - δ < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hQt_lt : Q t < 0 := by rw [← hQs_eq]; exact hlt t ht_gt ht_lt
      linarith [(h_before t ⟨ht_ge, ht_lt⟩).2]
  constructor
  · by_contra hlt
    push_neg at hlt
    set ε := (u1 t1 - u2 t1) / (2 * Real.exp (M * (t1 - t0)))
    have hε : 0 < ε := div_pos (by linarith) (mul_pos (by norm_num) (Real.exp_pos _))
    have h1 := (h_eps ε hε t1 ⟨le_of_lt ht01, le_refl _⟩).1
    have hmul : ε * Real.exp (M * (t1 - t0)) = (u1 t1 - u2 t1) / 2 := by
      simp only [ε]
      field_simp
    linarith
  · by_contra hlt
    push_neg at hlt
    set ε := (w1 t1 - w2 t1) / (2 * Real.exp (M * (t1 - t0)))
    have hε : 0 < ε := div_pos (by linarith) (mul_pos (by norm_num) (Real.exp_pos _))
    have h1 := (h_eps ε hε t1 ⟨le_of_lt ht01, le_refl _⟩).2
    have hmul : ε * Real.exp (M * (t1 - t0)) = (w1 t1 - w2 t1) / 2 := by
      simp only [ε]
      field_simp
    linarith

private lemma w_hasDerivAt {q A ω : ℝ} {θ v : ℝ → ℝ}
    (hq : 0 < q) (hsol : PendulumSolution q A ω θ v) (t : ℝ) :
    let lam := 1 / (2 * q)
    let w := fun s => v s + lam * θ s
    HasDerivAt θ (w t - lam * θ t) t ∧
    HasDerivAt w (-lam * w t + (lam ^ 2 * θ t - Real.sin (θ t)) + A * Real.cos (ω * t)) t := by
  intro lam w
  obtain ⟨hθ, hv⟩ := hsol t
  constructor
  · convert hθ using 1
    simp only [w]
    ring
  · have hw : HasDerivAt w
        ((A * Real.cos (ω * t) - (1 / q) * v t - Real.sin (θ t)) + lam * v t) t :=
      hv.add (hθ.const_mul lam)
    convert hw using 1
    simp only [w, lam]
    have hq0 : q ≠ 0 := ne_of_gt hq
    field_simp
    ring

private lemma uniform_bounds {q A ω : ℝ} {θ v : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hA : |A| < 1)
    (hsol : PendulumSolution q A ω θ v) :
    let lam := 1 / (2 * q)
    let w := fun s => v s + lam * θ s
    ∃ B > 0, ∃ L > 0,
      (∀ t ≥ 0, |θ t| ≤ B ∧ |w t| ≤ B ∧ |v t| ≤ B) ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → |θ t - θ s| ≤ L * |t - s| ∧ |v t - v s| ≤ L * |t - s|) := by
  intro lam w
  have hlam : 1 < lam := by
    simp only [lam]
    rw [one_lt_div (by linarith)]
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  -- Choose integer k1 for lower barrier c1 = -pi/2 + 2*pi*k1
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, -Real.pi / 2 + 2 * Real.pi * (k1 : ℝ) ≤ min (θ 0) (w 0 / lam) := by
    refine ⟨⌊(min (θ 0) (w 0 / lam) + Real.pi / 2) / (2 * Real.pi)⌋, ?_⟩
    have hfl := Int.floor_le ((min (θ 0) (w 0 / lam) + Real.pi / 2) / (2 * Real.pi))
    have hmul := (le_div_iff₀' hpi_pos).mp hfl
    linarith
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, max (θ 0) (w 0 / lam) ≤ Real.pi / 2 + 2 * Real.pi * (k2 : ℝ) := by
    refine ⟨⌈(max (θ 0) (w 0 / lam) - Real.pi / 2) / (2 * Real.pi)⌉, ?_⟩
    have hce := Int.le_ceil ((max (θ 0) (w 0 / lam) - Real.pi / 2) / (2 * Real.pi))
    have hmul := (div_le_iff₀' hpi_pos).mp hce
    linarith
  set c1 : ℝ := -Real.pi / 2 + 2 * Real.pi * (k1 : ℝ)
  set c2 : ℝ := Real.pi / 2 + 2 * Real.pi * (k2 : ℝ)
  have hsin_c1 : Real.sin c1 = -1 := by
    have : c1 = -Real.pi / 2 + (k1 : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hsin_c2 : Real.sin c2 = 1 := by
    have : c2 = Real.pi / 2 + (k2 : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hlower : ∀ t ≥ 0, c1 ≤ θ t ∧ lam * c1 ≤ w t := by
    refine comparison hlam (u1 := fun _ => c1) (w1 := fun _ => lam * c1) (u2 := θ) (w2 := w)
      (w1' := fun _ => 0)
      (w2' := fun t => -lam * w t + (lam ^ 2 * θ t - Real.sin (θ t)) + A * Real.cos (ω * t))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t _; exact (hasDerivAt_const t c1).congr_deriv (by ring)
    · intro t _; exact (w_hasDerivAt hq0 hsol t).1
    · intro t _; exact hasDerivAt_const t (lam * c1)
    · intro t _; exact (w_hasDerivAt hq0 hsol t).2
    · intro t _
      have hcos : |A * Real.cos (ω * t)| ≤ |A| := by
        rw [abs_mul]
        calc |A| * |Real.cos (ω * t)| ≤ |A| * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ = |A| := mul_one _
      have hAc : -1 ≤ A * Real.cos (ω * t) := by
        have := neg_le_of_abs_le hcos
        linarith
      rw [hsin_c1]
      linarith
    · exact le_trans hk1 (min_le_left _ _)
    · have := le_trans hk1 (min_le_right _ _)
      exact (le_div_iff₀ hlam_pos).mp this |> fun h => by linarith
  have hupper : ∀ t ≥ 0, θ t ≤ c2 ∧ w t ≤ lam * c2 := by
    refine comparison hlam (u1 := θ) (w1 := w) (u2 := fun _ => c2) (w2 := fun _ => lam * c2)
      (w1' := fun t => -lam * w t + (lam ^ 2 * θ t - Real.sin (θ t)) + A * Real.cos (ω * t))
      (w2' := fun _ => 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t _; exact (w_hasDerivAt hq0 hsol t).1
    · intro t _; exact (hasDerivAt_const t c2).congr_deriv (by ring)
    · intro t _; exact (w_hasDerivAt hq0 hsol t).2
    · intro t _; exact hasDerivAt_const t (lam * c2)
    · intro t _
      have hcos : |A * Real.cos (ω * t)| ≤ |A| := by
        rw [abs_mul]
        calc |A| * |Real.cos (ω * t)| ≤ |A| * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ = |A| := mul_one _
      have hAc : A * Real.cos (ω * t) ≤ 1 := by
        have := le_of_abs_le hcos
        linarith
      rw [hsin_c2]
      linarith
    · exact le_trans (le_max_left _ _) hk2
    · have := le_trans (le_max_right _ _) hk2
      exact (div_le_iff₀ hlam_pos).mp this |> fun h => by linarith
  set B0 : ℝ := max (max |c1| |c2|) (max |lam * c1| |lam * c2|) + 1
  have hB0_pos : 0 < B0 := by positivity
  set B : ℝ := (1 + lam) * B0
  have hB_pos : 0 < B := by positivity
  have hbd : ∀ t ≥ 0, |θ t| ≤ B ∧ |w t| ≤ B ∧ |v t| ≤ B := by
    intro t ht
    have hθ_bd : |θ t| ≤ B0 := by
      rw [abs_le]
      have h1 := (hlower t ht).1
      have h2 := (hupper t ht).1
      constructor
      · have : -|c1| ≤ c1 := neg_abs_le c1
        have : |c1| ≤ B0 := by
          have := le_max_left |c1| |c2|
          have := le_max_left (max |c1| |c2|) (max |lam * c1| |lam * c2|)
          linarith
        linarith
      · have : c2 ≤ |c2| := le_abs_self c2
        have : |c2| ≤ B0 := by
          have := le_max_right |c1| |c2|
          have := le_max_left (max |c1| |c2|) (max |lam * c1| |lam * c2|)
          linarith
        linarith
    have hw_bd : |w t| ≤ B0 := by
      rw [abs_le]
      have h1 := (hlower t ht).2
      have h2 := (hupper t ht).2
      constructor
      · have : -|lam * c1| ≤ lam * c1 := neg_abs_le _
        have : |lam * c1| ≤ B0 := by
          have := le_max_left |lam * c1| |lam * c2|
          have := le_max_right (max |c1| |c2|) (max |lam * c1| |lam * c2|)
          linarith
        linarith
      · have : lam * c2 ≤ |lam * c2| := le_abs_self _
        have : |lam * c2| ≤ B0 := by
          have := le_max_right |lam * c1| |lam * c2|
          have := le_max_right (max |c1| |c2|) (max |lam * c1| |lam * c2|)
          linarith
        linarith
    have hv_bd : |v t| ≤ B := by
      have hveq : v t = w t - lam * θ t := by simp only [w]; ring
      rw [hveq]
      calc |w t - lam * θ t| ≤ |w t| + |lam * θ t| := abs_sub _ _
        _ = |w t| + lam * |θ t| := by rw [abs_mul, abs_of_pos hlam_pos]
        _ ≤ B0 + lam * B0 := by gcongr
        _ = B := by ring
    refine ⟨?_, ?_, hv_bd⟩
    · nlinarith
    · nlinarith
  set L : ℝ := B + (1 + (1 / q) * B + 1)
  have hL_pos : 0 < L := by positivity
  refine ⟨B, hB_pos, L, hL_pos, hbd, ?_⟩
  have hθ_lip : ∀ s t, 0 ≤ s → 0 ≤ t → |θ t - θ s| ≤ L * |t - s| := by
    intro s t hs ht
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := θ) (f' := v) (s := Ici (0 : ℝ)) (C := L)
      (fun x _ => (hsol x).1.hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have := (hbd x hx).2.2
        have : 0 ≤ (1 / q) * B := by positivity
        linarith)
      (convex_Ici 0) hs ht
    simpa [Real.norm_eq_abs] using hnorm
  have hv_lip : ∀ s t, 0 ≤ s → 0 ≤ t → |v t - v s| ≤ L * |t - s| := by
    intro s t hs ht
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := v) (f' := fun x => A * Real.cos (ω * x) - (1 / q) * v x - Real.sin (θ x))
      (s := Ici (0 : ℝ)) (C := L)
      (fun x _ => (hsol x).2.hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have hvx := (hbd x hx).2.2
        have h1 : |A * Real.cos (ω * x)| ≤ 1 := by
          rw [abs_mul]
          calc |A| * |Real.cos (ω * x)| ≤ |A| * 1 := by gcongr; exact Real.abs_cos_le_one _
            _ = |A| := mul_one _
            _ ≤ 1 := le_of_lt hA
        have h2 : |(1 / q) * v x| ≤ (1 / q) * B := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hq0)]
          gcongr
        have h3 : |Real.sin (θ x)| ≤ 1 := Real.abs_sin_le_one _
        calc |A * Real.cos (ω * x) - (1 / q) * v x - Real.sin (θ x)|
            ≤ |A * Real.cos (ω * x) - (1 / q) * v x| + |Real.sin (θ x)| := abs_sub _ _
          _ ≤ |A * Real.cos (ω * x)| + |(1 / q) * v x| + |Real.sin (θ x)| := by
              gcongr; exact abs_sub _ _
          _ ≤ 1 + (1 / q) * B + 1 := by linarith
          _ ≤ L := by linarith)
      (convex_Ici 0) hs ht
    simpa [Real.norm_eq_abs] using hnorm
  exact fun s t hs ht => ⟨hθ_lip s t hs ht, hv_lip s t hs ht⟩

private lemma cos_add_period {ω : ℝ} (hω : 0 < ω) (t : ℝ) (n : ℕ) :
    Real.cos (ω * (t + (n : ℝ) * (2 * Real.pi / ω))) = Real.cos (ω * t) := by
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have harg : ω * (t + (n : ℝ) * (2 * Real.pi / ω)) = ω * t + (n : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [harg, Real.cos_add_nat_mul_two_pi]

private lemma exp_decay_of_opp_sign {q A ω : ℝ} {θ v : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hω : 0 < ω)
    (hsol : PendulumSolution q A ω θ v) :
    let lam := 1 / (2 * q)
    let T := 2 * Real.pi / ω
    let w := fun s => v s + lam * θ s
    let dθ := fun s => θ (s + T) - θ s
    let dw := fun s => w (s + T) - w s
    ((∀ t ≥ 0, dθ t < 0 ∧ 0 < dw t) ∨ (∀ t ≥ 0, 0 < dθ t ∧ dw t < 0)) →
    ∃ C ≥ 0, ∀ t ≥ 0, |dθ t| ≤ C * Real.exp (-lam * t) ∧ |dw t| ≤ C * Real.exp (-lam * t) := by
  intro lam T w dθ dw hcase
  have hlam : 1 < lam := by
    simp only [lam]
    rw [one_lt_div (by linarith)]
    linarith
  have hdθ_deriv : ∀ t, HasDerivAt dθ (-lam * dθ t + dw t) t := by
    intro t
    have h1 : HasDerivAt (fun s => θ (s + T)) (w (t + T) - lam * θ (t + T)) t := by
      have := (w_hasDerivAt hq0 hsol (t + T)).1.comp t ((hasDerivAt_id t).add_const T)
      simpa [Function.comp_def, w, lam] using this
    have h2 := (w_hasDerivAt hq0 hsol t).1
    exact (h1.sub h2).congr_deriv (by simp only [dθ, dw]; ring)
  have hdw_deriv : ∀ t, HasDerivAt dw
      (-lam * dw t + ((lam ^ 2 * θ (t + T) - Real.sin (θ (t + T))) -
        (lam ^ 2 * θ t - Real.sin (θ t)))) t := by
    intro t
    have h1 : HasDerivAt (fun s => w (s + T))
        (-lam * w (t + T) + (lam ^ 2 * θ (t + T) - Real.sin (θ (t + T))) + A * Real.cos (ω * (t + T))) t := by
      have := (w_hasDerivAt hq0 hsol (t + T)).2.comp t ((hasDerivAt_id t).add_const T)
      simpa [Function.comp_def, w, lam] using this
    have h2 := (w_hasDerivAt hq0 hsol t).2
    have hcos : Real.cos (ω * (t + T)) = Real.cos (ω * t) := by
      simpa [T] using cos_add_period hω t 1
    exact (h1.sub h2).congr_deriv (by rw [hcos]; simp only [dw]; ring)
  have h1_deriv : ∀ t, HasDerivAt (fun s => Real.exp (lam * s) * dθ s)
      (Real.exp (lam * t) * dw t) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      have hlin : HasDerivAt (fun s => lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      exact hlin.exp
    exact (hexp.mul (hdθ_deriv t)).congr_deriv (by ring)
  have h2_deriv : ∀ t, HasDerivAt (fun s => Real.exp (lam * s) * dw s)
      (Real.exp (lam * t) * ((lam ^ 2 * θ (t + T) - Real.sin (θ (t + T))) -
        (lam ^ 2 * θ t - Real.sin (θ t)))) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      have hlin : HasDerivAt (fun s => lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      exact hlin.exp
    exact (hexp.mul (hdw_deriv t)).congr_deriv (by ring)
  rcases hcase with hneg | hpos
  · refine ⟨max (-dθ 0) (dw 0), le_trans (le_of_lt (hneg 0 (le_refl 0)).2) (le_max_right _ _), ?_⟩
    intro t ht
    have hmono1 : MonotoneOn (fun s => Real.exp (lam * s) * dθ s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (h1_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (h1_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [(h1_deriv s).deriv]
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hneg s (le_of_lt (by simpa using hs))).2)
    have hanti2 : AntitoneOn (fun s => Real.exp (lam * s) * dw s) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (h2_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (h2_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [(h2_deriv s).deriv]
      have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
      have hle : θ (s + T) ≤ θ s := by linarith [(hneg s hs0).1]
      have hg : lam ^ 2 * θ (s + T) - Real.sin (θ (s + T)) ≤ lam ^ 2 * θ s - Real.sin (θ s) :=
        g_mono hlam hle
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hg)
    have he1 : dθ 0 ≤ Real.exp (lam * t) * dθ t := by
      have := hmono1 (mem_Ici.mpr (le_refl 0)) ht ht
      simpa using this
    have he2 : Real.exp (lam * t) * dw t ≤ dw 0 := by
      have := hanti2 (mem_Ici.mpr (le_refl 0)) ht ht
      simpa using this
    have hexp_mul : Real.exp (-lam * t) = (Real.exp (lam * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    constructor
    · rw [abs_of_neg (hneg t ht).1, hexp_mul, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
      have : -dθ t * Real.exp (lam * t) ≤ -dθ 0 := by linarith
      calc -dθ t * Real.exp (lam * t) ≤ -dθ 0 := this
        _ ≤ max (-dθ 0) (dw 0) := le_max_left _ _
    · rw [abs_of_pos (hneg t ht).2, hexp_mul, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
      calc dw t * Real.exp (lam * t) = Real.exp (lam * t) * dw t := mul_comm _ _
        _ ≤ dw 0 := he2
        _ ≤ max (-dθ 0) (dw 0) := le_max_right _ _
  · refine ⟨max (dθ 0) (-dw 0), le_trans (le_of_lt (hpos 0 (le_refl 0)).1) (le_max_left _ _), ?_⟩
    intro t ht
    have hanti1 : AntitoneOn (fun s => Real.exp (lam * s) * dθ s) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (h1_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (h1_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [(h1_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (le_of_lt (hpos s (le_of_lt (by simpa using hs))).2)
    have hmono2 : MonotoneOn (fun s => Real.exp (lam * s) * dw s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (h2_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (h2_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [(h2_deriv s).deriv]
      have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
      have hle : θ s ≤ θ (s + T) := by linarith [(hpos s hs0).1]
      have hg : lam ^ 2 * θ s - Real.sin (θ s) ≤ lam ^ 2 * θ (s + T) - Real.sin (θ (s + T)) :=
        g_mono hlam hle
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr hg)
    have he1 : Real.exp (lam * t) * dθ t ≤ dθ 0 := by
      have := hanti1 (mem_Ici.mpr (le_refl 0)) ht ht
      simpa using this
    have he2 : dw 0 ≤ Real.exp (lam * t) * dw t := by
      have := hmono2 (mem_Ici.mpr (le_refl 0)) ht ht
      simpa using this
    have hexp_mul : Real.exp (-lam * t) = (Real.exp (lam * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    constructor
    · rw [abs_of_pos (hpos t ht).1, hexp_mul, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
      calc dθ t * Real.exp (lam * t) = Real.exp (lam * t) * dθ t := mul_comm _ _
        _ ≤ dθ 0 := he1
        _ ≤ max (dθ 0) (-dw 0) := le_max_left _ _
    · rw [abs_of_neg (hpos t ht).2, hexp_mul, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
      have : -dw t * Real.exp (lam * t) ≤ -dw 0 := by linarith
      calc -dw t * Real.exp (lam * t) ≤ -dw 0 := this
        _ ≤ max (dθ 0) (-dw 0) := le_max_right _ _

private lemma pointwise_tendsto {q A ω : ℝ} {θ v : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hA : |A| < 1) (hω : 0 < ω)
    (hsol : PendulumSolution q A ω θ v) :
    let T := 2 * Real.pi / ω
    ∀ t : ℝ, ∃ xt vt : ℝ,
      Tendsto (fun n : ℕ => θ (t + (n : ℝ) * T)) atTop (𝓝 xt) ∧
      Tendsto (fun n : ℕ => v (t + (n : ℝ) * T)) atTop (𝓝 vt) := by
  intro T
  set lam := 1 / (2 * q)
  set w := fun s => v s + lam * θ s
  set dθ := fun s => θ (s + T) - θ s
  set dw := fun s => w (s + T) - w s
  have hlam : 1 < lam := by
    simp only [lam]
    rw [one_lt_div (by linarith)]
    linarith
  have hT_pos : 0 < T := by positivity
  obtain ⟨B, hB_pos, _, _, hbd, _⟩ := uniform_bounds hq0 hq1 hA hsol
  -- Show θ and w converge for every t, then deduce v = w - lam * θ converges.
  have hconv_θw : ∀ t : ℝ, ∃ xt yt : ℝ,
      Tendsto (fun n : ℕ => θ (t + (n : ℝ) * T)) atTop (𝓝 xt) ∧
      Tendsto (fun n : ℕ => w (t + (n : ℝ) * T)) atTop (𝓝 yt) := by
    by_cases h1 : ∃ t0 ≥ 0, 0 ≤ dθ t0 ∧ 0 ≤ dw t0
    · obtain ⟨t0, ht0, hdθ0, hdw0⟩ := h1
      have hcomp : ∀ s ≥ t0, θ s ≤ θ (s + T) ∧ w s ≤ w (s + T) := by
        refine comparison hlam (u1 := θ) (w1 := w)
          (u2 := fun s => θ (s + T)) (w2 := fun s => w (s + T))
          (w1' := fun s => -lam * w s + (lam ^ 2 * θ s - Real.sin (θ s)) + A * Real.cos (ω * s))
          (w2' := fun s => -lam * w (s + T) + (lam ^ 2 * θ (s + T) - Real.sin (θ (s + T))) +
            A * Real.cos (ω * (s + T)))
          (fun s _ => (w_hasDerivAt hq0 hsol s).1)
          (fun s _ => by
            have := (w_hasDerivAt hq0 hsol (s + T)).1.comp s ((hasDerivAt_id s).add_const T)
            simpa [Function.comp_def, w, lam] using this)
          (fun s _ => (w_hasDerivAt hq0 hsol s).2)
          (fun s _ => by
            have := (w_hasDerivAt hq0 hsol (s + T)).2.comp s ((hasDerivAt_id s).add_const T)
            simpa [Function.comp_def, w, lam] using this)
          (fun s _ => by
            have hcos : Real.cos (ω * (s + T)) = Real.cos (ω * s) := by
              simpa [T] using cos_add_period hω s 1
            rw [hcos]; linarith)
          (by linarith) (by linarith)
      intro t
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((t0 - t) / T)
      have hstart : t0 ≤ t + (N0 : ℝ) * T := by
        have := (div_lt_iff₀ hT_pos).mp hN0
        linarith
      have hmono_θ : Monotone (fun k : ℕ => θ (t + ((k + N0 : ℕ) : ℝ) * T)) := by
        refine monotone_nat_of_le_succ fun k => ?_
        have hge : t0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
          have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
          nlinarith
        have heq : t + (((k + 1 + N0 : ℕ) : ℝ)) * T = (t + ((k + N0 : ℕ) : ℝ) * T) + T := by
          push_cast; ring
        rw [heq]
        exact (hcomp _ hge).1
      have hmono_w : Monotone (fun k : ℕ => w (t + ((k + N0 : ℕ) : ℝ) * T)) := by
        refine monotone_nat_of_le_succ fun k => ?_
        have hge : t0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
          have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
          nlinarith
        have heq : t + (((k + 1 + N0 : ℕ) : ℝ)) * T = (t + ((k + N0 : ℕ) : ℝ) * T) + T := by
          push_cast; ring
        rw [heq]
        exact (hcomp _ hge).2
      have hbdd_θ : BddAbove (range (fun k : ℕ => θ (t + ((k + N0 : ℕ) : ℝ) * T))) := by
        refine ⟨B, ?_⟩
        rintro _ ⟨k, rfl⟩
        have hge : 0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
          have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
          nlinarith
        exact le_trans (le_abs_self _) (hbd _ hge).1
      have hbdd_w : BddAbove (range (fun k : ℕ => w (t + ((k + N0 : ℕ) : ℝ) * T))) := by
        refine ⟨B, ?_⟩
        rintro _ ⟨k, rfl⟩
        have hge : 0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
          have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
          nlinarith
        exact le_trans (le_abs_self _) (hbd _ hge).2.1
      refine ⟨⨆ k : ℕ, θ (t + ((k + N0 : ℕ) : ℝ) * T),
              ⨆ k : ℕ, w (t + ((k + N0 : ℕ) : ℝ) * T), ?_, ?_⟩
      · exact (tendsto_add_atTop_iff_nat N0).mp (tendsto_atTop_ciSup hmono_θ hbdd_θ)
      · exact (tendsto_add_atTop_iff_nat N0).mp (tendsto_atTop_ciSup hmono_w hbdd_w)
    · by_cases h2 : ∃ t0 ≥ 0, dθ t0 ≤ 0 ∧ dw t0 ≤ 0
      · obtain ⟨t0, ht0, hdθ0, hdw0⟩ := h2
        have hcomp : ∀ s ≥ t0, θ (s + T) ≤ θ s ∧ w (s + T) ≤ w s := by
          refine comparison hlam (u1 := fun s => θ (s + T)) (w1 := fun s => w (s + T))
            (u2 := θ) (w2 := w)
            (w1' := fun s => -lam * w (s + T) + (lam ^ 2 * θ (s + T) - Real.sin (θ (s + T))) +
              A * Real.cos (ω * (s + T)))
            (w2' := fun s => -lam * w s + (lam ^ 2 * θ s - Real.sin (θ s)) + A * Real.cos (ω * s))
            (fun s _ => by
              have := (w_hasDerivAt hq0 hsol (s + T)).1.comp s ((hasDerivAt_id s).add_const T)
              simpa [Function.comp_def, w, lam] using this)
            (fun s _ => (w_hasDerivAt hq0 hsol s).1)
            (fun s _ => by
              have := (w_hasDerivAt hq0 hsol (s + T)).2.comp s ((hasDerivAt_id s).add_const T)
              simpa [Function.comp_def, w, lam] using this)
            (fun s _ => (w_hasDerivAt hq0 hsol s).2)
            (fun s _ => by
              have hcos : Real.cos (ω * (s + T)) = Real.cos (ω * s) := by
                simpa [T] using cos_add_period hω s 1
              rw [hcos]; linarith)
            (by linarith) (by linarith)
        intro t
        obtain ⟨N0, hN0⟩ := exists_nat_gt ((t0 - t) / T)
        have hstart : t0 ≤ t + (N0 : ℝ) * T := by
          have := (div_lt_iff₀ hT_pos).mp hN0
          linarith
        have hanti_θ : Antitone (fun k : ℕ => θ (t + ((k + N0 : ℕ) : ℝ) * T)) := by
          refine antitone_nat_of_succ_le fun k => ?_
          have hge : t0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
            have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            nlinarith
          have heq : t + (((k + 1 + N0 : ℕ) : ℝ)) * T = (t + ((k + N0 : ℕ) : ℝ) * T) + T := by
            push_cast; ring
          rw [heq]
          exact (hcomp _ hge).1
        have hanti_w : Antitone (fun k : ℕ => w (t + ((k + N0 : ℕ) : ℝ) * T)) := by
          refine antitone_nat_of_succ_le fun k => ?_
          have hge : t0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
            have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            nlinarith
          have heq : t + (((k + 1 + N0 : ℕ) : ℝ)) * T = (t + ((k + N0 : ℕ) : ℝ) * T) + T := by
            push_cast; ring
          rw [heq]
          exact (hcomp _ hge).2
        have hbdd_θ : BddBelow (range (fun k : ℕ => θ (t + ((k + N0 : ℕ) : ℝ) * T))) := by
          refine ⟨-B, ?_⟩
          rintro _ ⟨k, rfl⟩
          have hge : 0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
            have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            nlinarith
          exact neg_le_of_abs_le (hbd _ hge).1
        have hbdd_w : BddBelow (range (fun k : ℕ => w (t + ((k + N0 : ℕ) : ℝ) * T))) := by
          refine ⟨-B, ?_⟩
          rintro _ ⟨k, rfl⟩
          have hge : 0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
            have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            nlinarith
          exact neg_le_of_abs_le (hbd _ hge).2.1
        refine ⟨⨅ k : ℕ, θ (t + ((k + N0 : ℕ) : ℝ) * T),
                ⨅ k : ℕ, w (t + ((k + N0 : ℕ) : ℝ) * T), ?_, ?_⟩
        · exact (tendsto_add_atTop_iff_nat N0).mp (tendsto_atTop_ciInf hanti_θ hbdd_θ)
        · exact (tendsto_add_atTop_iff_nat N0).mp (tendsto_atTop_ciInf hanti_w hbdd_w)
      · -- Case 3: dθ and dw have strictly opposite signs on [0, ∞)
        push_neg at h1 h2
        have hne0 : ∀ s ≥ 0, dθ s ≠ 0 := by
          intro s hs heq
          by_cases hw : 0 ≤ dw s
          · linarith [h1 s hs (le_of_eq heq.symm)]
          · push_neg at hw
            linarith [h2 s hs (le_of_eq heq)]
        have hdθ_cont : Continuous dθ := by
          have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun s => (hsol s).1.continuousAt
          exact (hθ_cont.comp (continuous_id.add continuous_const)).sub hθ_cont
        have hopp : (∀ s ≥ 0, dθ s < 0 ∧ 0 < dw s) ∨ (∀ s ≥ 0, 0 < dθ s ∧ dw s < 0) := by
          rcases lt_or_gt_of_ne (hne0 0 (le_refl 0)) with h0 | h0
          · left
            intro s hs
            have hlt : dθ s < 0 := by
              by_contra hge
              push_neg at hge
              have h0mem : (0 : ℝ) ∈ Icc (dθ 0) (dθ s) := ⟨le_of_lt h0, hge⟩
              obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hs hdθ_cont.continuousOn h0mem
              exact hne0 c hc.1 hce
            exact ⟨hlt, h2 s hs (le_of_lt hlt)⟩
          · right
            intro s hs
            have hgt : 0 < dθ s := by
              by_contra hle
              push_neg at hle
              have h0mem : (0 : ℝ) ∈ Icc (dθ s) (dθ 0) := ⟨hle, le_of_lt h0⟩
              obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hs hdθ_cont.continuousOn h0mem
              exact hne0 c hc.1 hce
            exact ⟨hgt, h1 s hs (le_of_lt hgt)⟩
        obtain ⟨C, hC_nonneg, hdecay⟩ := exp_decay_of_opp_sign hq0 hq1 hω hsol hopp
        intro t
        obtain ⟨N0, hN0⟩ := exists_nat_gt (-t / T)
        have hstart : 0 ≤ t + (N0 : ℝ) * T := by
          have := (div_lt_iff₀ hT_pos).mp hN0
          linarith
        set r : ℝ := Real.exp (-lam * T)
        have hr_lt : r < 1 := by
          rw [Real.exp_lt_one_iff]
          nlinarith
        have hcauchy_θ : CauchySeq (fun k : ℕ => θ (t + ((k + N0 : ℕ) : ℝ) * T)) := by
          refine cauchySeq_of_le_geometric r C hr_lt fun k => ?_
          have hge : 0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
            have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            nlinarith
          have heq : t + (((k + 1 + N0 : ℕ) : ℝ)) * T = (t + ((k + N0 : ℕ) : ℝ) * T) + T := by
            push_cast; ring
          rw [Real.dist_eq, abs_sub_comm, heq]
          calc |θ (t + ((k + N0 : ℕ) : ℝ) * T + T) - θ (t + ((k + N0 : ℕ) : ℝ) * T)|
              ≤ C * Real.exp (-lam * (t + ((k + N0 : ℕ) : ℝ) * T)) := (hdecay _ hge).1
            _ ≤ C * Real.exp (-lam * ((k : ℝ) * T)) := by
                apply mul_le_mul_of_nonneg_left _ hC_nonneg
                apply Real.exp_le_exp.mpr
                have : (k : ℝ) * T ≤ t + ((k + N0 : ℕ) : ℝ) * T := by push_cast; linarith
                nlinarith
            _ = C * r ^ k := by
                rw [← Real.exp_nat_mul]
                congr 2; ring
        have hcauchy_w : CauchySeq (fun k : ℕ => w (t + ((k + N0 : ℕ) : ℝ) * T)) := by
          refine cauchySeq_of_le_geometric r C hr_lt fun k => ?_
          have hge : 0 ≤ t + ((k + N0 : ℕ) : ℝ) * T := by
            have : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
            nlinarith
          have heq : t + (((k + 1 + N0 : ℕ) : ℝ)) * T = (t + ((k + N0 : ℕ) : ℝ) * T) + T := by
            push_cast; ring
          rw [Real.dist_eq, abs_sub_comm, heq]
          calc |w (t + ((k + N0 : ℕ) : ℝ) * T + T) - w (t + ((k + N0 : ℕ) : ℝ) * T)|
              ≤ C * Real.exp (-lam * (t + ((k + N0 : ℕ) : ℝ) * T)) := (hdecay _ hge).2
            _ ≤ C * Real.exp (-lam * ((k : ℝ) * T)) := by
                apply mul_le_mul_of_nonneg_left _ hC_nonneg
                apply Real.exp_le_exp.mpr
                have : (k : ℝ) * T ≤ t + ((k + N0 : ℕ) : ℝ) * T := by push_cast; linarith
                nlinarith
            _ = C * r ^ k := by
                rw [← Real.exp_nat_mul]
                congr 2; ring
        obtain ⟨xt, hxt⟩ := cauchySeq_tendsto_of_complete hcauchy_θ
        obtain ⟨yt, hyt⟩ := cauchySeq_tendsto_of_complete hcauchy_w
        exact ⟨xt, yt, (tendsto_add_atTop_iff_nat N0).mp hxt, (tendsto_add_atTop_iff_nat N0).mp hyt⟩
  intro t
  obtain ⟨xt, yt, hxt, hyt⟩ := hconv_θw t
  refine ⟨xt, yt - lam * xt, hxt, ?_⟩
  have hv_eq : (fun n : ℕ => v (t + (n : ℝ) * T)) =
      (fun n : ℕ => w (t + (n : ℝ) * T) - lam * θ (t + (n : ℝ) * T)) := by
    ext n; simp only [w]; ring
  rw [hv_eq]
  exact hyt.sub (hxt.const_mul lam)

private lemma tendstoUniformlyOn_Icc_of_lip {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b L : ℝ} {N0 : ℕ}
    (hL : 0 ≤ L)
    (hlip : ∀ n ≥ N0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f n t - f n s| ≤ L * |t - s|)
    (hpw : ∀ t ∈ Icc a b, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    TendstoUniformlyOn f g atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hab : b < a
  · filter_upwards with n t ht
    linarith [ht.1, ht.2]
  push_neg at hab
  have hg_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g t - g s| ≤ L * |t - s| := by
    intro s hs t ht
    have hlim : Tendsto (fun n => |f n t - f n s|) atTop (𝓝 |g t - g s|) :=
      ((hpw t ht).sub (hpw s hs)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N0] with n hn
    exact hlip n hn s hs t ht
  set δ := ε / (3 * (L + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm_pos : 0 < m + 1 := Nat.succ_pos m
  set step := (b - a) / ((m + 1 : ℕ) : ℝ)
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    have h1 : b - a < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  set grid : Fin (m + 2) → ℝ := fun j => a + (j : ℝ) * step
  have hgrid_mem : ∀ j : Fin (m + 2), grid j ∈ Icc a b := by
    intro j
    constructor
    · simp only [grid]
      have : 0 ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      linarith
    · simp only [grid, step]
      have hj : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc a + (j : ℝ) * ((b - a) / ((m + 1 : ℕ) : ℝ))
          ≤ a + ((m + 1 : ℕ) : ℝ) * ((b - a) / ((m + 1 : ℕ) : ℝ)) := by gcongr
        _ = b := by field_simp; ring
  have hfin : ∀ᶠ n in atTop, ∀ j : Fin (m + 2), |f n (grid j) - g (grid j)| < ε / 3 := by
    rw [eventually_all]
    intro j
    have h := (Metric.tendsto_atTop.mp (hpw (grid j) (hgrid_mem j))) (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := h
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa [Real.dist_eq] using hN n hn
  filter_upwards [hfin, eventually_ge_atTop N0] with n hfn hn t ht
  rw [Real.dist_eq, abs_sub_comm]
  by_cases hba : b = a
  · have hta : t = grid ⟨0, Nat.succ_pos _⟩ := by
      simp only [grid, Nat.cast_zero, zero_mul, add_zero]
      linarith [ht.1, ht.2]
    rw [hta]
    linarith [hfn ⟨0, Nat.succ_pos _⟩]
  have hstep_pos : 0 < step := div_pos (lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm (sub_ne_zero.mpr hba)))
    (by positivity)
  set idx : ℕ := min (m + 1) ⌊(t - a) / step⌋₊
  have hidx_lt : idx < m + 2 := Nat.lt_succ_of_le (min_le_left _ _)
  set j : Fin (m + 2) := ⟨idx, hidx_lt⟩
  have hdist_tj : |t - grid j| ≤ step := by
    have hq_nonneg : 0 ≤ (t - a) / step := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hstep_pos)
    have hq_le : (t - a) / step ≤ ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hstep_pos]
      have hmul : ((m + 1 : ℕ) : ℝ) * step = b - a := by
        simp only [step]; field_simp
      linarith [ht.2]
    have hfl_le : ⌊(t - a) / step⌋₊ ≤ m + 1 := Nat.floor_le_of_le hq_le
    have hidx_eq : idx = ⌊(t - a) / step⌋₊ := min_eq_right hfl_le
    have h1 : (idx : ℝ) ≤ (t - a) / step := by
      rw [hidx_eq]; exact Nat.floor_le hq_nonneg
    have h2 : (t - a) / step < (idx : ℝ) + 1 := by
      rw [hidx_eq]; exact Nat.lt_floor_add_one _
    have h1' : (idx : ℝ) * step ≤ t - a := (le_div_iff₀ hstep_pos).mp h1
    have h2' : t - a < ((idx : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp h2
    rw [abs_le]
    simp only [grid, j]
    constructor <;> linarith
  have htri : |f n t - g t| ≤ |f n t - f n (grid j)| + |f n (grid j) - g (grid j)| + |g (grid j) - g t| := by
    have h1 := abs_sub_le (f n t) (f n (grid j)) (g t)
    have h2 := abs_sub_le (f n (grid j)) (g (grid j)) (g t)
    linarith
  have hA1 : |f n t - f n (grid j)| ≤ L * step :=
    le_trans (hlip n hn (grid j) (hgrid_mem j) t ht) (mul_le_mul_of_nonneg_left hdist_tj hL)
  have hA2 : |f n (grid j) - g (grid j)| < ε / 3 := hfn j
  have hA3 : |g (grid j) - g t| ≤ L * step := by
    rw [abs_sub_comm]
    exact le_trans (hg_lip (grid j) (hgrid_mem j) t ht) (mul_le_mul_of_nonneg_left hdist_tj hL)
  have hLstep : L * step < ε / 3 := by
    have : L * step ≤ L * δ := mul_le_mul_of_nonneg_left (le_of_lt hstep_lt) hL
    have : L * δ < (L + 1) * δ := by nlinarith
    have : (L + 1) * δ = ε / 3 := by
      simp only [δ]; field_simp
    linarith
  linarith

end OMA.P_mo_369109

theorem OMA.solution : type_of% @OMA.S_mo_369109.main := by
  intro q amplitude frequency hq0 hq1 hA hω angle velocity hsol
  dsimp only
  set T : ℝ := 2 * Real.pi / frequency
  have hT_pos : 0 < T := by positivity
  obtain ⟨B, hB_pos, L, hL_pos, hbd, hlip⟩ := OMA.P_mo_369109.uniform_bounds hq0 hq1 hA hsol
  have hpw := OMA.P_mo_369109.pointwise_tendsto hq0 hq1 hA hω hsol
  choose x v hx_lim hv_lim using hpw
  have hx_per : Function.Periodic x T := by
    intro t
    have h1 : Tendsto (fun n : ℕ => angle (t + ((n + 1 : ℕ) : ℝ) * T)) atTop (𝓝 (x t)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hx_lim t)
    have h2 : (fun n : ℕ => angle (t + ((n + 1 : ℕ) : ℝ) * T)) =
        (fun n : ℕ => angle ((t + T) + (n : ℝ) * T)) := by
      ext n; congr 1; push_cast; ring
    rw [h2] at h1
    exact tendsto_nhds_unique (hx_lim (t + T)) h1
  have hv_per : Function.Periodic v T := by
    intro t
    have h1 : Tendsto (fun n : ℕ => velocity (t + ((n + 1 : ℕ) : ℝ) * T)) atTop (𝓝 (v t)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hv_lim t)
    have h2 : (fun n : ℕ => velocity (t + ((n + 1 : ℕ) : ℝ) * T)) =
        (fun n : ℕ => velocity ((t + T) + (n : ℝ) * T)) := by
      ext n; congr 1; push_cast; ring
    rw [h2] at h1
    exact tendsto_nhds_unique (hv_lim (t + T)) h1
  have hunif_Icc : ∀ a b : ℝ,
      TendstoUniformlyOn (fun (n : ℕ) t => angle (t + (n : ℝ) * T)) x atTop (Icc a b) ∧
      TendstoUniformlyOn (fun (n : ℕ) t => velocity (t + (n : ℝ) * T)) v atTop (Icc a b) := by
    intro a b
    obtain ⟨N0, hN0⟩ := exists_nat_gt (-a / T)
    have hstart : ∀ n ≥ N0, ∀ s ∈ Icc a b, 0 ≤ s + (n : ℝ) * T := by
      intro n hn s hs
      have h1 : -a < (N0 : ℝ) * T := (div_lt_iff₀ hT_pos).mp hN0
      have h2 : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith [hs.1]
    constructor
    · refine OMA.P_mo_369109.tendstoUniformlyOn_Icc_of_lip (N0 := N0) (le_of_lt hL_pos) ?_ (fun t _ => hx_lim t)
      intro n hn s hs t ht
      have h := (hlip (s + (n : ℝ) * T) (t + (n : ℝ) * T) (hstart n hn s hs) (hstart n hn t ht)).1
      simpa [add_sub_add_right_eq_sub] using h
    · refine OMA.P_mo_369109.tendstoUniformlyOn_Icc_of_lip (N0 := N0) (le_of_lt hL_pos) ?_ (fun t _ => hv_lim t)
      intro n hn s hs t ht
      have h := (hlip (s + (n : ℝ) * T) (t + (n : ℝ) * T) (hstart n hn s hs) (hstart n hn t ht)).2
      simpa [add_sub_add_right_eq_sub] using h
  have hsol_lim : PendulumSolution q amplitude frequency x v := by
    intro t
    have hux := (hunif_Icc (t - 1) (t + 1)).1.mono Ioo_subset_Icc_self
    have huv := (hunif_Icc (t - 1) (t + 1)).2.mono Ioo_subset_Icc_self
    have ht_mem : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    constructor
    · refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo huv ?_ (fun s _ => hx_lim s) ht_mem
      filter_upwards with n s _
      have := (hsol (s + (n : ℝ) * T)).1.comp s ((hasDerivAt_id s).add_const ((n : ℝ) * T))
      simpa [Function.comp_def, T] using this
    · have huv' : TendstoUniformlyOn
          (fun (n : ℕ) s => amplitude * Real.cos (frequency * s) - (1 / q) * velocity (s + (n : ℝ) * T) -
            Real.sin (angle (s + (n : ℝ) * T)))
          (fun s => amplitude * Real.cos (frequency * s) - (1 / q) * v s - Real.sin (x s))
          atTop (Ioo (t - 1) (t + 1)) := by
        rw [Metric.tendstoUniformlyOn_iff] at hux huv ⊢
        intro ε hε
        have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
        have h1 := huv (ε / (2 * (1 / q))) (by positivity)
        have h2 := hux (ε / 2) (by linarith)
        filter_upwards [h1, h2] with n hv_n hx_n s hs
        rw [Real.dist_eq]
        have hv_d : |v s - velocity (s + (n : ℝ) * T)| < ε / (2 * (1 / q)) := by
          simpa [Real.dist_eq] using hv_n s hs
        have hx_d : |x s - angle (s + (n : ℝ) * T)| < ε / 2 := by
          simpa [Real.dist_eq] using hx_n s hs
        have hsin_d : |Real.sin (x s) - Real.sin (angle (s + (n : ℝ) * T))| < ε / 2 :=
          lt_of_le_of_lt (OMA.P_mo_369109.abs_sin_sub_sin_le _ _) hx_d
        have heq : (amplitude * Real.cos (frequency * s) - (1 / q) * v s - Real.sin (x s)) -
            (amplitude * Real.cos (frequency * s) - (1 / q) * velocity (s + (n : ℝ) * T) -
              Real.sin (angle (s + (n : ℝ) * T))) =
            -(1 / q) * (v s - velocity (s + (n : ℝ) * T)) -
              (Real.sin (x s) - Real.sin (angle (s + (n : ℝ) * T))) := by ring
        rw [heq]
        calc |-(1 / q) * (v s - velocity (s + (n : ℝ) * T)) -
                (Real.sin (x s) - Real.sin (angle (s + (n : ℝ) * T)))|
            ≤ |-(1 / q) * (v s - velocity (s + (n : ℝ) * T))| +
                |Real.sin (x s) - Real.sin (angle (s + (n : ℝ) * T))| := abs_sub _ _
          _ = (1 / q) * |v s - velocity (s + (n : ℝ) * T)| +
                |Real.sin (x s) - Real.sin (angle (s + (n : ℝ) * T))| := by
                rw [abs_mul, abs_neg, abs_of_pos hqinv]
          _ < (1 / q) * (ε / (2 * (1 / q))) + ε / 2 := by gcongr
          _ = ε := by field_simp; ring
      refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo huv' ?_ (fun s _ => hv_lim s) ht_mem
      filter_upwards with n s _
      have hcomp := (hsol (s + (n : ℝ) * T)).2.comp s ((hasDerivAt_id s).add_const ((n : ℝ) * T))
      have hcos := OMA.P_mo_369109.cos_add_period hω s n
      simpa [Function.comp_def, T, hcos] using hcomp
  constructor
  · refine ⟨x, v, hsol_lim, hx_per, hv_per, ?_⟩
    have hux := (hunif_Icc 0 T).1
    have huv := (hunif_Icc 0 T).2
    rw [Metric.tendstoUniformlyOn_iff] at hux huv ⊢
    intro ε hε
    filter_upwards [hux ε hε, huv ε hε] with n hx_n hv_n t ht
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hx_n t ht, hv_n t ht⟩
  · intro m winding hm hshift
    have hiter : ∀ j : ℕ, ∀ t : ℝ,
        angle (t + ((j * m : ℕ) : ℝ) * T) = angle t + (j : ℝ) * (winding : ℝ) * (2 * Real.pi) := by
      intro j
      induction j with
      | zero => intro t; simp
      | succ j ih =>
        intro t
        have heq : t + (((j + 1) * m : ℕ) : ℝ) * T = (t + ((j * m : ℕ) : ℝ) * T) + (m : ℝ) * T := by
          push_cast; ring
        rw [heq, hshift, ih t]
        push_cast; ring
    have hwinding : winding = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(winding : ℝ)| := by
        have : (1 : ℤ) ≤ |winding| := Int.one_le_abs hne
        exact_mod_cast this
      have h2pi : 0 < 2 * Real.pi := by positivity
      obtain ⟨j, hj⟩ := exists_nat_gt ((B + |angle 0|) / (2 * Real.pi))
      have hge0 : 0 ≤ (0 : ℝ) + ((j * m : ℕ) : ℝ) * T := by positivity
      have hbd_j : |angle (0 + ((j * m : ℕ) : ℝ) * T)| ≤ B := (hbd _ hge0).1
      rw [hiter j 0] at hbd_j
      have hlow : (j : ℝ) * (2 * Real.pi) - |angle 0| ≤
          |angle 0 + (j : ℝ) * (winding : ℝ) * (2 * Real.pi)| := by
        have h1 : |(j : ℝ) * (winding : ℝ) * (2 * Real.pi)| - |angle 0| ≤
            |angle 0 + (j : ℝ) * (winding : ℝ) * (2 * Real.pi)| := by
          have := abs_sub_abs_le_abs_sub ((j : ℝ) * (winding : ℝ) * (2 * Real.pi)) (-angle 0)
          simpa [sub_neg_eq_add, add_comm] using this
        have h2 : (j : ℝ) * (2 * Real.pi) ≤ |(j : ℝ) * (winding : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos h2pi]
          calc (j : ℝ) * (2 * Real.pi) = (j : ℝ) * 1 * (2 * Real.pi) := by ring
            _ ≤ (j : ℝ) * |(winding : ℝ)| * (2 * Real.pi) := by gcongr
        linarith
      have hj' : B + |angle 0| < (j : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hj
      linarith
    have hper_m : ∀ t : ℝ, angle (t + (m : ℝ) * T) = angle t := by
      intro t
      simpa [hwinding] using hshift t
    have hv_per_m : ∀ t : ℝ, velocity (t + (m : ℝ) * T) = velocity t := by
      intro t
      have h1 : HasDerivAt (fun s => angle (s + (m : ℝ) * T)) (velocity (t + (m : ℝ) * T)) t := by
        have := (hsol (t + (m : ℝ) * T)).1.comp t ((hasDerivAt_id t).add_const ((m : ℝ) * T))
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun s => angle (s + (m : ℝ) * T)) (velocity t) t := by
        have hfun : (fun s => angle (s + (m : ℝ) * T)) = angle := funext hper_m
        rw [hfun]
        exact (hsol t).1
      exact h1.unique h2
    have hv_iter : ∀ j : ℕ, ∀ t : ℝ, velocity (t + ((j * m : ℕ) : ℝ) * T) = velocity t := by
      intro j
      induction j with
      | zero => intro t; simp
      | succ j ih =>
        intro t
        have heq : t + (((j + 1) * m : ℕ) : ℝ) * T = (t + ((j * m : ℕ) : ℝ) * T) + (m : ℝ) * T := by
          push_cast; ring
        rw [heq, hv_per_m, ih t]
    have hsub_tendsto : Tendsto (fun j : ℕ => j * m) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun j hj => by nlinarith⟩
    have hθ_eq_x : angle = x := by
      ext t
      have hlim1 : Tendsto (fun j : ℕ => angle (t + ((j * m : ℕ) : ℝ) * T)) atTop (𝓝 (x t)) :=
        (hx_lim t).comp hsub_tendsto
      have hconst : (fun j : ℕ => angle (t + ((j * m : ℕ) : ℝ) * T)) = fun _ => angle t := by
        ext j; simpa [hwinding] using hiter j t
      rw [hconst] at hlim1
      exact tendsto_nhds_unique tendsto_const_nhds hlim1
    have hv_eq_v : velocity = v := by
      ext t
      have hlim1 : Tendsto (fun j : ℕ => velocity (t + ((j * m : ℕ) : ℝ) * T)) atTop (𝓝 (v t)) :=
        (hv_lim t).comp hsub_tendsto
      have hconst : (fun j : ℕ => velocity (t + ((j * m : ℕ) : ℝ) * T)) = fun _ => velocity t := by
        ext j; exact hv_iter j t
      rw [hconst] at hlim1
      exact tendsto_nhds_unique tendsto_const_nhds hlim1
    exact ⟨hwinding, hθ_eq_x ▸ hx_per, hv_eq_v ▸ hv_per⟩
