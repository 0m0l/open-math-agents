import OMAStatements.S_mo_358064
import Mathlib
-- Credit: @pankajarm

open Set

namespace X118w3b

theorem mvt0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {b C : ℝ}
    (hb : 0 ≤ b) (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t) (hC : ∀ t ∈ Icc 0 b, ‖f' t‖ ≤ C) :
    ‖f b - f 0‖ ≤ C * b := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := 0) (b := b)
    (fun t ht => (hf t ht).hasDerivWithinAt) (fun t ht => hC t (Ico_subset_Icc_self ht)) b
    ⟨hb, le_rfl⟩
  simpa using this

theorem hasDerivAt_B (s t : ℝ) :
    HasDerivAt (fun t : ℝ => s * (2 * t + 2 * t ^ 2)) (s * (2 + 4 * t)) t := by
  have := (((hasDerivAt_id' t).const_mul 2).fun_add ((hasDerivAt_pow 2 t).const_mul 2)).const_mul s
  exact this.congr_deriv (by push_cast; ring)

theorem geoBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x y v : E) (ρ K s : ℝ)
    (hK : ∀ p, dist p x < 2 * ρ → ‖Γ p‖ ≤ K)
    (hK0 : 0 ≤ K) (hy : dist y x < ρ) (hs : 0 < s) (hv : ‖v‖ ≤ s) (hsρ : 4 * s ≤ ρ)
    (hKs : 25 * K * s ≤ 1)
    (γ dγ : ℝ → E) (h0 : γ 0 = y) (h1 : dγ 0 = v)
    (hg : OMA.S_mo_358064.IsGeodesicOn01 Γ γ dγ) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - y‖ ≤ 4 * s ∧ ‖dγ t - v‖ ≤ 4 * s := by
  let f : ℝ → E × E := fun t => (γ t - y, dγ t - v)
  have hfd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (dγ t, -(Γ (γ t) (dγ t) (dγ t))) t := fun t ht =>
    ((hg t ht).1.sub_const y).prodMk ((hg t ht).2.sub_const v)
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := f) (a := 0) (b := 1)
    (f' := fun t => (dγ t, -(Γ (γ t) (dγ t) (dγ t))))
    (B := fun t => s * (2 * t + 2 * t ^ 2)) (B' := fun t => s * (2 + 4 * t))
    (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hfd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [f, h0, h1])
    (fun t => hasDerivAt_B s t)
    (by
      intro t ht hft
      have ht0 := ht.1
      have ht1 := ht.2
      have hA : ‖γ t - y‖ ≤ s * (2 * t + 2 * t ^ 2) := hft ▸ norm_fst_le (f t)
      have hB : ‖dγ t - v‖ ≤ s * (2 * t + 2 * t ^ 2) := hft ▸ norm_snd_le (f t)
      have hB4 : s * (2 * t + 2 * t ^ 2) ≤ 4 * s := by
        calc s * (2 * t + 2 * t ^ 2) ≤ s * 4 := mul_le_mul_of_nonneg_left (by nlinarith) hs.le
          _ = 4 * s := by ring
      have hd : ‖dγ t‖ ≤ s * (1 + 2 * t + 2 * t ^ 2) := by
        calc ‖dγ t‖ = ‖(dγ t - v) + v‖ := by rw [sub_add_cancel]
          _ ≤ ‖dγ t - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      have hdist : dist (γ t) x < 2 * ρ := by
        calc dist (γ t) x ≤ dist (γ t) y + dist y x := dist_triangle _ _ _
          _ < 4 * s + ρ := by rw [dist_eq_norm]; linarith
          _ ≤ 2 * ρ := by linarith
      have hΓ := hK _ hdist
      have hd5 : ‖dγ t‖ ≤ 5 * s := by linarith
      have hq : ‖Γ (γ t) (dγ t) (dγ t)‖ ≤ K * (5 * s) * (5 * s) := by
        calc _ ≤ ‖Γ (γ t) (dγ t)‖ * ‖dγ t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖Γ (γ t)‖ * ‖dγ t‖ * ‖dγ t‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * (5 * s) * (5 * s) := by gcongr
      show ‖((dγ t, -(Γ (γ t) (dγ t) (dγ t))) : E × E)‖ < s * (2 + 4 * t)
      rw [Prod.norm_def, max_lt_iff, norm_neg]
      have hp1 : 0 < s * (1 + 2 * t - 2 * t ^ 2) := mul_pos hs (by nlinarith)
      have hp2 : 0 < s * (1 + 4 * t) := mul_pos hs (by linarith)
      have hp3 : K * (5 * s) * (5 * s) ≤ s := by
        have := mul_le_mul_of_nonneg_right hKs hs.le
        nlinarith
      constructor
      · linarith
      · linarith)
  intro t ht
  have := key ht
  have hB4 : s * (2 * t + 2 * t ^ 2) ≤ 4 * s := by
    have := ht.1; have := ht.2
    calc s * (2 * t + 2 * t ^ 2) ≤ s * 4 := mul_le_mul_of_nonneg_left (by nlinarith) hs.le
      _ = 4 * s := by ring
  exact ⟨(norm_fst_le (f t)).trans (this.trans hB4), (norm_snd_le (f t)).trans (this.trans hB4)⟩

theorem flowBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (x y : E) (ρ M h : ℝ) (hM : ∀ p, dist p x < 2 * ρ → ‖V p‖ ≤ M)
    (hy : dist y x < ρ) (hhρ : (M + 1) * h ≤ ρ) (hM0 : 0 ≤ M)
    (φ : ℝ → E) (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc 0 h, HasDerivAt φ (V (φ t)) t) :
    ∀ t ∈ Icc 0 h, ‖φ t - y‖ ≤ (M + 1) * t := by
  have hfd : ∀ t ∈ Icc 0 h, HasDerivAt (fun t => φ t - y) (V (φ t)) t := fun t ht =>
    (hφ t ht).sub_const y
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun t => φ t - y) (a := 0)
    (b := h) (f' := fun t => V (φ t)) (B := fun t => (M + 1) * t) (B' := fun _ => M + 1)
    (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hfd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [h0]) (fun t => by simpa using (hasDerivAt_id t).const_mul (M + 1)) ?_
  intro t ht hft
  have hdist : dist (φ t) x < 2 * ρ := by
    calc dist (φ t) x ≤ dist (φ t) y + dist y x := dist_triangle _ _ _
      _ < (M + 1) * t + ρ := by rw [dist_eq_norm]; linarith
      _ ≤ 2 * ρ := by nlinarith [ht.2]
  have := hM _ hdist
  show ‖V (φ t)‖ < M + 1
  linarith

end X118w3b

namespace X118w3b

theorem locBound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F) (x : E) (hg : ContinuousAt g x) :
    ∃ r > 0, ∀ p, dist p x < r → ‖g p‖ ≤ ‖g x‖ + 1 := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  refine ⟨r, hr, fun p hp => ?_⟩
  have := h hp
  rw [dist_eq_norm] at this
  calc ‖g p‖ = ‖(g p - g x) + g x‖ := by rw [sub_add_cancel]
    _ ≤ ‖g p - g x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ ‖g x‖ + 1 := by linarith

theorem part2 : ∀ h : ℝ, 0 < h → ∀ z₁ z₂ : ℝ,
    OMA.S_mo_358064.IsExpValue (fun _ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 (h • (fun x : ℝ => x) 1) z₁ →
    OMA.S_mo_358064.IsFlowValue (fun x : ℝ => x) 1 h z₂ → h ^ 2 / 2 ≤ ‖z₁ - z₂‖ := by
  intro h hh z₁ z₂ ⟨γ, dγ, h0, h1, hg, hz1⟩ ⟨φ, hφ0, hφ, hz2⟩
  simp only [smul_eq_mul, mul_one] at h1
  have hd : ∀ t ∈ Icc (0:ℝ) 1, dγ t = h := by
    intro t ht
    have := mvt0 (f := dγ) (f' := fun _ => 0) (C := 0) ht.1
      (fun u hu => by
        have := (hg u ⟨hu.1, hu.2.trans ht.2⟩).2
        simpa using this) (fun _ _ => by simp)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, h1] at this
    exact this
  have hγ : γ 1 = 1 + h := by
    have := mvt0 (f := fun t => γ t - t * h) (f' := fun _ => 0) (C := 0) zero_le_one
      (fun u hu => by
        have h2 := ((hg u hu).1).fun_sub ((hasDerivAt_id' u).mul_const h)
        rw [hd u hu] at h2
        exact h2.congr_deriv (by ring)) (fun _ _ => by simp)
    have h3 := norm_le_zero_iff.1 (this.trans_eq (zero_mul _))
    rw [sub_eq_zero, h0] at h3
    linarith
  have hφh : φ h = Real.exp h := by
    have := mvt0 (f := fun t => Real.exp (-t) * φ t) (f' := fun _ => 0) (C := 0) hh.le
      (fun u hu => by
        have h2 := ((hasDerivAt_neg u).exp).fun_mul (hφ u hu)
        exact h2.congr_deriv (by beta_reduce; ring)) (fun _ _ => by simp)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hφ0] at this
    simp only [neg_zero, Real.exp_zero, mul_one] at this
    have h3 : Real.exp h * (Real.exp (-h) * φ h) = Real.exp h := by rw [this, mul_one]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
    exact h3
  rw [← hz1, ← hz2, hγ, hφh, Real.norm_eq_abs]
  have := Real.quadratic_le_exp_of_nonneg hh.le
  have := sq_nonneg h
  rw [abs_of_nonpos (by linarith)]
  linarith

end X118w3b

namespace X118w3b

theorem part1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (hΓ : Continuous Γ) (hV : ContDiff ℝ 1 V)
    (x : E) : ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
      ∀ z₁ z₂ : E, OMA.S_mo_358064.IsExpValue Γ y (h • V y) z₁ →
        OMA.S_mo_358064.IsFlowValue V y h z₂ → ‖z₁ - z₂‖ ≤ C * h ^ 2 := by
  obtain ⟨r1, hr1, hK⟩ := locBound Γ x hΓ.continuousAt
  obtain ⟨r2, hr2, hM⟩ := locBound V x hV.continuous.continuousAt
  obtain ⟨r3, hr3, hL⟩ := locBound (fderiv ℝ V) x (hV.continuous_fderiv one_ne_zero).continuousAt
  obtain ⟨K, hKdef⟩ : ∃ K, K = ‖Γ x‖ + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = ‖V x‖ + 1 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = ‖fderiv ℝ V x‖ + 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min r1 (min r2 r3) / 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hL0 : 0 < L := by rw [hLdef]; positivity
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hball : ∀ p, dist p x < 2 * ρ → ‖Γ p‖ ≤ K ∧ ‖V p‖ ≤ M ∧ ‖fderiv ℝ V p‖ ≤ L := by
    intro p hp
    have e : 2 * ρ = min r1 (min r2 r3) := by rw [hρdef]; ring
    rw [e] at hp
    refine ⟨?_, ?_, ?_⟩
    · rw [hKdef]; exact hK p (lt_of_lt_of_le hp (min_le_left _ _))
    · rw [hMdef]; exact hM p (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))
    · rw [hLdef]; exact hL p (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))
  have hLip : ∀ p q, dist p x < 2 * ρ → dist q x < 2 * ρ → ‖V p - V q‖ ≤ L * ‖p - q‖ := by
    intro p q hp hq
    have := (convex_ball x (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := V)
      (fun z _ => (hV.differentiable one_ne_zero).differentiableAt) (fun z hz => (hball z hz).2.2)
      (Metric.mem_ball.2 hq) (Metric.mem_ball.2 hp)
    exact this
  refine ⟨min ρ (min (ρ / (4 * (M + 1))) (1 / (25 * K * (M + 1)))), by positivity,
    25 * K * (M + 1) ^ 2 + L * (M + 1), ?_⟩
  intro y hy h hh hhδ z₁ z₂ ⟨γ, dγ, h0, h1, hg, hz1⟩ ⟨φ, hφ0, hφ, hz2⟩
  have hyρ : dist y x < ρ := lt_of_lt_of_le hy (min_le_left _ _)
  have hh1 : h ≤ ρ / (4 * (M + 1)) := hhδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : h ≤ 1 / (25 * K * (M + 1)) := hhδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, hsdef⟩ : ∃ s, s = h * (M + 1) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  have hsρ : 4 * s ≤ ρ := by
    rw [hsdef]; rw [le_div_iff₀ (by positivity)] at hh1; linarith
  have hKs : 25 * K * s ≤ 1 := by
    rw [hsdef]; rw [le_div_iff₀ (by positivity)] at hh2; linarith
  have hVy := (hball y (by linarith)).2.1
  have hv : ‖h • V y‖ ≤ s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, hsdef]; nlinarith
  have gb := geoBound Γ x y (h • V y) ρ K s (fun p hp => (hball p hp).1) hK0.le hyρ hs hv hsρ hKs
    γ dγ h0 h1 hg
  -- second-derivative bound
  have hq : ∀ t ∈ Icc (0:ℝ) 1, ‖-(Γ (γ t) (dγ t) (dγ t))‖ ≤ 25 * K * s ^ 2 := by
    intro t ht
    obtain ⟨g1, g2⟩ := gb t ht
    have hd5 : ‖dγ t‖ ≤ 5 * s := by
      calc ‖dγ t‖ = ‖(dγ t - h • V y) + h • V y‖ := by rw [sub_add_cancel]
        _ ≤ ‖dγ t - h • V y‖ + ‖h • V y‖ := norm_add_le _ _
        _ ≤ 5 * s := by linarith
    have hdist : dist (γ t) x < 2 * ρ := by
      calc dist (γ t) x ≤ dist (γ t) y + dist y x := dist_triangle _ _ _
        _ < 4 * s + ρ := by rw [dist_eq_norm]; linarith
        _ ≤ 2 * ρ := by linarith
    have hΓ' := (hball _ hdist).1
    rw [norm_neg]
    calc _ ≤ ‖Γ (γ t) (dγ t)‖ * ‖dγ t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Γ (γ t)‖ * ‖dγ t‖ * ‖dγ t‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (5 * s) * (5 * s) := by gcongr
      _ = 25 * K * s ^ 2 := by ring
  have hdv : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t - h • V y‖ ≤ 25 * K * s ^ 2 := by
    intro t ht
    have := mvt0 (f := dγ) (f' := fun u => -(Γ (γ u) (dγ u) (dγ u))) ht.1
      (fun u hu => (hg u ⟨hu.1, hu.2.trans ht.2⟩).2)
      (fun u hu => hq u ⟨hu.1, hu.2.trans ht.2⟩)
    rw [h1] at this
    have h25 : 0 ≤ 25 * K * s ^ 2 := by positivity
    calc _ ≤ 25 * K * s ^ 2 * t := this
      _ ≤ 25 * K * s ^ 2 * 1 := by gcongr; exact ht.2
      _ = _ := by ring
  have hgeo : ‖γ 1 - h • V y - y‖ ≤ 25 * K * s ^ 2 := by
    have := mvt0 (f := fun t => γ t - t • (h • V y)) (f' := fun t => dγ t - h • V y)
      zero_le_one
      (fun u hu => by
        have h2 := ((hg u hu).1).fun_sub ((hasDerivAt_id' u).smul_const (h • V y))
        exact h2.congr_deriv (by simp))
      hdv
    simpa [h0, sub_sub] using this
  -- flow
  have fb := flowBound V x y ρ M h (fun p hp => (hball p hp).2.1) hyρ
    (by rw [le_div_iff₀ (by positivity)] at hh1; nlinarith) hM0.le φ hφ0 hφ
  have hfl : ‖φ h - h • V y - y‖ ≤ L * (M + 1) * h * h := by
    have := mvt0 (f := fun t => φ t - t • V y) (f' := fun t => V (φ t) - V y) hh.le
      (fun u hu => by
        have h2 := (hφ u hu).fun_sub ((hasDerivAt_id' u).smul_const (V y))
        exact h2.congr_deriv (by simp))
      (fun u hu => by
        have hb := fb u hu
        have hu' : (M + 1) * u ≤ (M + 1) * h := by gcongr; exact hu.2
        have hdist : dist (φ u) x < 2 * ρ := by
          calc dist (φ u) x ≤ dist (φ u) y + dist y x := dist_triangle _ _ _
            _ < (M + 1) * h + ρ := by rw [dist_eq_norm]; linarith
            _ ≤ 2 * ρ := by rw [le_div_iff₀ (by positivity)] at hh1; nlinarith
        calc ‖V (φ u) - V y‖ ≤ L * ‖φ u - y‖ := hLip _ _ hdist (by linarith)
          _ ≤ L * ((M + 1) * h) := by gcongr; linarith
          _ = L * (M + 1) * h := by ring)
    simpa [hφ0, sub_sub] using this
  rw [← hz1, ← hz2]
  have : γ 1 - φ h = (γ 1 - h • V y - y) - (φ h - h • V y - y) := by abel
  rw [this]
  calc _ ≤ ‖γ 1 - h • V y - y‖ + ‖φ h - h • V y - y‖ := norm_sub_le _ _
    _ ≤ 25 * K * s ^ 2 + L * (M + 1) * h * h := add_le_add hgeo hfl
    _ = _ := by rw [hsdef]; ring

end X118w3b

namespace X118w3b

theorem locLip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → F) (hg : ContDiff ℝ 1 g) (x : E) :
    ∃ r > 0, ∃ Lg ≥ 0, ∀ p q, dist p x < r → dist q x < r → ‖g p - g q‖ ≤ Lg * ‖p - q‖ := by
  obtain ⟨r, hr, hb⟩ := locBound (fderiv ℝ g) x (hg.continuous_fderiv one_ne_zero).continuousAt
  refine ⟨r, hr, ‖fderiv ℝ g x‖ + 1, by positivity, fun p q hp hq => ?_⟩
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
    (fun z _ => (hg.differentiable one_ne_zero).differentiableAt) (fun z hz => hb z hz)
    (Metric.mem_ball.2 hq) (Metric.mem_ball.2 hp)

theorem bil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E)
    (K : ℝ) (hB : ‖B‖ ≤ K) (u w : E) : ‖B u w‖ ≤ K * ‖u‖ * ‖w‖ := by
  calc ‖B u w‖ ≤ ‖B‖ * ‖u‖ * ‖w‖ := B.le_opNorm₂ u w
    _ ≤ K * ‖u‖ * ‖w‖ := by gcongr

end X118w3b

namespace X118w3b

set_option maxHeartbeats 4000000 in
theorem part3 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (hΓ : ContDiff ℝ 1 Γ) (hV : ContDiff ℝ 2 V)
    (x : E) : ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
      ∀ z₁ z₂ : E,
        OMA.S_mo_358064.IsExpValue Γ y
          (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))) z₁ →
        OMA.S_mo_358064.IsFlowValue V y h z₂ → ‖z₁ - z₂‖ ≤ C * h ^ 3 := by
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hW : ContDiff ℝ 1 (fun p => fderiv ℝ V p (V p)) :=
    (hV.fderiv_right (m := 1) (by norm_num)).clm_apply hV1
  obtain ⟨r1, hr1, hK⟩ := locBound Γ x hΓ.continuous.continuousAt
  obtain ⟨r2, hr2, hM⟩ := locBound V x hV1.continuous.continuousAt
  obtain ⟨r3, hr3, hMW⟩ := locBound (fun p => fderiv ℝ V p (V p)) x hW.continuous.continuousAt
  obtain ⟨r4, hr4, LG, hLG0, hLG⟩ := locLip Γ hΓ x
  obtain ⟨r5, hr5, LW, hLW0, hLW⟩ := locLip _ hW x
  obtain ⟨K, hKdef⟩ : ∃ K, K = ‖Γ x‖ + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = ‖V x‖ + 1 := ⟨_, rfl⟩
  obtain ⟨MW, hMWdef⟩ : ∃ MW, MW = ‖fderiv ℝ V x (V x)‖ + 1 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = min r1 (min r2 (min r3 (min r4 r5))) := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = m / 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hMW0 : 0 < MW := by rw [hMWdef]; positivity
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hm1 : m ≤ r1 := by rw [hmdef]; exact min_le_left _ _
  have hm2 : m ≤ r2 := by rw [hmdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ r3 := by
    rw [hmdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm4 : m ≤ r4 := by
    rw [hmdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hm5 : m ≤ r5 := by
    rw [hmdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have e2 : 2 * ρ = m := by rw [hρdef]; ring
  have hballK : ∀ p, dist p x < 2 * ρ → ‖Γ p‖ ≤ K := fun p hp => by
    rw [hKdef]; exact hK p (by linarith)
  have hballM : ∀ p, dist p x < 2 * ρ → ‖V p‖ ≤ M := fun p hp => by
    rw [hMdef]; exact hM p (by linarith)
  have hballMW : ∀ p, dist p x < 2 * ρ → ‖fderiv ℝ V p (V p)‖ ≤ MW := fun p hp => by
    rw [hMWdef]; exact hMW p (by linarith)
  have hLipG : ∀ p q, dist p x < 2 * ρ → dist q x < 2 * ρ → ‖Γ p - Γ q‖ ≤ LG * ‖p - q‖ :=
    fun p q hp hq => hLG p q (by linarith) (by linarith)
  have hLipW : ∀ p q, dist p x < 2 * ρ → dist q x < 2 * ρ →
      ‖fderiv ℝ V p (V p) - fderiv ℝ V q (V q)‖ ≤ LW * ‖p - q‖ :=
    fun p q hp hq => hLW p q (by linarith) (by linarith)
  obtain ⟨A, hAdef⟩ : ∃ A, A = MW + K * M * M := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAdef]; positivity
  obtain ⟨S, hSdef⟩ : ∃ S, S = M + A + 1 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSdef]; positivity
  refine ⟨min 1 (min ρ (min (ρ / (4 * S)) (min (1 / (25 * K * S)) (ρ / (M + 1))))),
    by positivity,
    (100 * LG + 150 * K ^ 2) * S ^ 3 + LW * (M + 1) + (K * M * A + K * A ^ 2) / 2, ?_⟩
  intro y hy h hh hhδ z₁ z₂ ⟨γ, dγ, h0, h1, hg, hz1⟩ ⟨φ, hφ0, hφ, hz2⟩
  have hh0 : h ≤ 1 := hhδ.trans (min_le_left _ _)
  have hyρ : dist y x < ρ := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
  have hh1 : h ≤ ρ / (4 * S) :=
    hhδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh2 : h ≤ 1 / (25 * K * S) := hhδ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hh3 : h ≤ ρ / (M + 1) := hhδ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  rw [le_div_iff₀ (by positivity)] at hh1 hh2 hh3
  have hyb : dist y x < 2 * ρ := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = h * S := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  have hsρ : 4 * s ≤ ρ := by rw [hsdef]; linarith
  have hKs : 25 * K * s ≤ 1 := by rw [hsdef]; linarith
  obtain ⟨a, hadef⟩ : ∃ a, a = fderiv ℝ V y (V y) + Γ y (V y) (V y) := ⟨_, rfl⟩
  have hVy := hballM y hyb
  have hKy := hballK y hyb
  have ha : ‖a‖ ≤ A := by
    rw [hadef, hAdef]
    calc _ ≤ ‖fderiv ℝ V y (V y)‖ + ‖Γ y (V y) (V y)‖ := norm_add_le _ _
      _ ≤ MW + K * M * M := by
        gcongr
        · exact hballMW y hyb
        · calc _ ≤ K * ‖V y‖ * ‖V y‖ := bil _ K hKy _ _
            _ ≤ K * M * M := by gcongr
  obtain ⟨v, hvdef⟩ : ∃ v, v = h • V y + (h ^ 2 / 2) • a := ⟨_, rfl⟩
  rw [← hadef, ← hvdef] at h1
  have hv : ‖v‖ ≤ s := by
    rw [hvdef, hsdef, hSdef]
    calc _ ≤ ‖h • V y‖ + ‖(h ^ 2 / 2) • a‖ := norm_add_le _ _
      _ = h * ‖V y‖ + h ^ 2 / 2 * ‖a‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh,
          abs_of_nonneg (by positivity)]
      _ ≤ h * M + h ^ 2 / 2 * A := by gcongr
      _ ≤ h * (M + A + 1) := by
        have hh2' : h ^ 2 ≤ h := by nlinarith
        have : h ^ 2 / 2 * A ≤ h * A := by
          have := mul_le_mul_of_nonneg_right hh2' hA0.le
          nlinarith
        nlinarith
  have gb := geoBound Γ x y v ρ K s hballK hK0.le hyρ hs hv hsρ hKs γ dγ h0 h1 hg
  have hloc : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t‖ ≤ 5 * s ∧ dist (γ t) x < 2 * ρ := by
    intro t ht
    obtain ⟨g1, g2⟩ := gb t ht
    refine ⟨?_, ?_⟩
    · calc ‖dγ t‖ = ‖(dγ t - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖dγ t - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 5 * s := by linarith
    · calc dist (γ t) x ≤ dist (γ t) y + dist y x := dist_triangle _ _ _
        _ < 4 * s + ρ := by rw [dist_eq_norm]; linarith
        _ ≤ 2 * ρ := by linarith
  have hq : ∀ t ∈ Icc (0:ℝ) 1, ‖-(Γ (γ t) (dγ t) (dγ t))‖ ≤ 25 * K * s ^ 2 := by
    intro t ht
    obtain ⟨hd5, hdist⟩ := hloc t ht
    rw [norm_neg]
    calc _ ≤ K * ‖dγ t‖ * ‖dγ t‖ := bil _ K (hballK _ hdist) _ _
      _ ≤ K * (5 * s) * (5 * s) := by gcongr
      _ = 25 * K * s ^ 2 := by ring
  have hdv : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t - v‖ ≤ 25 * K * s ^ 2 := by
    intro t ht
    have := mvt0 (f := dγ) (f' := fun u => -(Γ (γ u) (dγ u) (dγ u))) ht.1
      (fun u hu => (hg u ⟨hu.1, hu.2.trans ht.2⟩).2)
      (fun u hu => hq u ⟨hu.1, hu.2.trans ht.2⟩)
    rw [h1] at this
    have h25 : 0 ≤ 25 * K * s ^ 2 := by positivity
    calc _ ≤ 25 * K * s ^ 2 * t := this
      _ ≤ 25 * K * s ^ 2 * 1 := by gcongr; exact ht.2
      _ = _ := by ring
  -- second order for the geodesic
  have hq2 : ∀ t ∈ Icc (0:ℝ) 1,
      ‖-(Γ (γ t) (dγ t) (dγ t)) + Γ y v v‖ ≤ (100 * LG + 150 * K ^ 2) * s ^ 3 := by
    intro t ht
    obtain ⟨hd5, hdist⟩ := hloc t ht
    have g1 := (gb t ht).1
    have hdvt := hdv t ht
    have e : -(Γ (γ t) (dγ t) (dγ t)) + Γ y v v =
        -((Γ (γ t) - Γ y) (dγ t) (dγ t) + Γ y (dγ t - v) (dγ t) + Γ y v (dγ t - v)) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [e, norm_neg]
    have b1 : ‖(Γ (γ t) - Γ y) (dγ t) (dγ t)‖ ≤ (LG * (4 * s)) * (5 * s) * (5 * s) := by
      calc _ ≤ (LG * (4 * s)) * ‖dγ t‖ * ‖dγ t‖ := by
            apply bil
            calc _ ≤ LG * ‖γ t - y‖ := hLipG _ _ hdist hyb
              _ ≤ LG * (4 * s) := by gcongr
        _ ≤ _ := by gcongr
    have b2 : ‖Γ y (dγ t - v) (dγ t)‖ ≤ K * (25 * K * s ^ 2) * (5 * s) := by
      calc _ ≤ K * ‖dγ t - v‖ * ‖dγ t‖ := bil _ K hKy _ _
        _ ≤ _ := by gcongr
    have b3 : ‖Γ y v (dγ t - v)‖ ≤ K * s * (25 * K * s ^ 2) := by
      calc _ ≤ K * ‖v‖ * ‖dγ t - v‖ := bil _ K hKy _ _
        _ ≤ _ := by gcongr
    calc _ ≤ ‖(Γ (γ t) - Γ y) (dγ t) (dγ t) + Γ y (dγ t - v) (dγ t)‖ + ‖Γ y v (dγ t - v)‖ :=
          norm_add_le _ _
      _ ≤ ‖(Γ (γ t) - Γ y) (dγ t) (dγ t)‖ + ‖Γ y (dγ t - v) (dγ t)‖ + ‖Γ y v (dγ t - v)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ LG * (4 * s) * (5 * s) * (5 * s) + K * (25 * K * s ^ 2) * (5 * s) +
          K * s * (25 * K * s ^ 2) := add_le_add (add_le_add b1 b2) b3
      _ = _ := by ring
  have hG1 : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t - v + t • Γ y v v‖ ≤ (100 * LG + 150 * K ^ 2) * s ^ 3 := by
    intro t ht
    have := mvt0 (f := fun u => dγ u - v + u • Γ y v v)
      (f' := fun u => -(Γ (γ u) (dγ u) (dγ u)) + Γ y v v) ht.1
      (fun u hu => by
        have h2 := (((hg u ⟨hu.1, hu.2.trans ht.2⟩).2).sub_const v).fun_add
          ((hasDerivAt_id' u).smul_const (Γ y v v))
        exact h2.congr_deriv (by simp))
      (fun u hu => hq2 u ⟨hu.1, hu.2.trans ht.2⟩)
    simp only [h1, sub_self, zero_smul, add_zero, sub_zero] at this
    have h3 : 0 ≤ (100 * LG + 150 * K ^ 2) * s ^ 3 := by positivity
    calc _ ≤ _ := this
      _ ≤ (100 * LG + 150 * K ^ 2) * s ^ 3 * 1 := by gcongr; exact ht.2
      _ = _ := by ring
  have hgeo : ‖γ 1 - v + (1 / 2 : ℝ) • Γ y v v - y‖ ≤ (100 * LG + 150 * K ^ 2) * s ^ 3 := by
    have := mvt0 (f := fun u => γ u - u • v + (u ^ 2 / 2) • Γ y v v)
      (f' := fun u => dγ u - v + u • Γ y v v) zero_le_one
      (fun u hu => by
        have h2 := (((hg u hu).1).fun_sub ((hasDerivAt_id' u).smul_const v)).fun_add
          (((hasDerivAt_pow 2 u).div_const 2).smul_const (Γ y v v))
        exact h2.congr_deriv (by simp <;> module))
      hG1
    have e : (fun u : ℝ => γ u - u • v + (u ^ 2 / 2) • Γ y v v) 1 -
        (fun u : ℝ => γ u - u • v + (u ^ 2 / 2) • Γ y v v) 0 =
        γ 1 - v + (1 / 2 : ℝ) • Γ y v v - y := by
      simp only [h0]; norm_num
    rw [e] at this
    simpa using this
  -- flow
  have fb := flowBound V x y ρ M h hballM hyρ (by linarith) hM0.le φ hφ0 hφ
  have hφb : ∀ u ∈ Icc 0 h, dist (φ u) x < 2 * ρ := by
    intro u hu
    have hb := fb u hu
    have hu' : (M + 1) * u ≤ (M + 1) * h := by gcongr; exact hu.2
    calc dist (φ u) x ≤ dist (φ u) y + dist y x := dist_triangle _ _ _
      _ < (M + 1) * h + ρ := by rw [dist_eq_norm]; linarith
      _ ≤ 2 * ρ := by linarith
  have hF1 : ∀ t ∈ Icc 0 h, ‖V (φ t) - V y - t • fderiv ℝ V y (V y)‖ ≤ LW * (M + 1) * h * h := by
    intro t ht
    have := mvt0 (f := fun u => V (φ u) - V y - u • fderiv ℝ V y (V y))
      (f' := fun u => fderiv ℝ V (φ u) (V (φ u)) - fderiv ℝ V y (V y)) ht.1
      (fun u hu => by
        have hu' : u ∈ Icc 0 h := ⟨hu.1, hu.2.trans ht.2⟩
        have hc : HasDerivAt (fun u => V (φ u)) (fderiv ℝ V (φ u) (V (φ u))) u :=
          ((hV1.differentiable one_ne_zero) (φ u)).hasFDerivAt.comp_hasDerivAt u (hφ u hu')
        have h2 := (hc.sub_const (V y)).fun_sub ((hasDerivAt_id' u).smul_const
          (fderiv ℝ V y (V y)))
        exact h2.congr_deriv (by simp))
      (fun u hu => by
        have hu' : u ∈ Icc 0 h := ⟨hu.1, hu.2.trans ht.2⟩
        have hb := fb u hu'
        have hu2 : (M + 1) * u ≤ (M + 1) * h := by gcongr; exact hu'.2
        calc _ ≤ LW * ‖φ u - y‖ := hLipW _ _ (hφb u hu') hyb
          _ ≤ LW * ((M + 1) * h) := by gcongr; linarith
          _ = LW * (M + 1) * h := by ring)
    simp only [hφ0, sub_self, zero_smul, sub_zero] at this
    have h3 : 0 ≤ LW * (M + 1) * h := by positivity
    calc _ ≤ _ := this
      _ ≤ LW * (M + 1) * h * h := by gcongr; exact ht.2
  have hfl : ‖φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y)‖ ≤
      LW * (M + 1) * h * h * h := by
    have := mvt0 (f := fun u => φ u - y - u • V y - (u ^ 2 / 2) • fderiv ℝ V y (V y))
      (f' := fun u => V (φ u) - V y - u • fderiv ℝ V y (V y)) hh.le
      (fun u hu => by
        have h2 := (((hφ u hu).sub_const y).fun_sub ((hasDerivAt_id' u).smul_const (V y))).fun_sub
          (((hasDerivAt_pow 2 u).div_const 2).smul_const (fderiv ℝ V y (V y)))
        exact h2.congr_deriv (by simp <;> module))
      hF1
    simpa [hφ0] using this
  -- bilinear remainder
  have hD : ‖Γ y v v - (h ^ 2) • Γ y (V y) (V y)‖ ≤ (K * M * A + K * A ^ 2) * h ^ 3 := by
    have e : Γ y v v - (h ^ 2) • Γ y (V y) (V y) =
        h • Γ y (V y) ((h ^ 2 / 2) • a) + h • Γ y ((h ^ 2 / 2) • a) (V y) +
          Γ y ((h ^ 2 / 2) • a) ((h ^ 2 / 2) • a) := by
      rw [hvdef]
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      module
    rw [e]
    have hb : ‖(h ^ 2 / 2) • a‖ ≤ h ^ 2 / 2 * A := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
    have c1 : ‖h • Γ y (V y) ((h ^ 2 / 2) • a)‖ ≤ h * (K * M * (h ^ 2 / 2 * A)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      gcongr
      calc _ ≤ K * ‖V y‖ * ‖(h ^ 2 / 2) • a‖ := bil _ K hKy _ _
        _ ≤ _ := by gcongr
    have c2 : ‖h • Γ y ((h ^ 2 / 2) • a) (V y)‖ ≤ h * (K * (h ^ 2 / 2 * A) * M) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      gcongr
      calc _ ≤ K * ‖(h ^ 2 / 2) • a‖ * ‖V y‖ := bil _ K hKy _ _
        _ ≤ _ := by gcongr
    have c3 : ‖Γ y ((h ^ 2 / 2) • a) ((h ^ 2 / 2) • a)‖ ≤ K * (h ^ 2 / 2 * A) * (h ^ 2 / 2 * A) := by
      calc _ ≤ K * ‖(h ^ 2 / 2) • a‖ * ‖(h ^ 2 / 2) • a‖ := bil _ K hKy _ _
        _ ≤ _ := by gcongr
    have hh4 : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one hh.le hh0 (by norm_num)
    calc _ ≤ ‖h • Γ y (V y) ((h ^ 2 / 2) • a) + h • Γ y ((h ^ 2 / 2) • a) (V y)‖ +
          ‖Γ y ((h ^ 2 / 2) • a) ((h ^ 2 / 2) • a)‖ := norm_add_le _ _
      _ ≤ ‖h • Γ y (V y) ((h ^ 2 / 2) • a)‖ + ‖h • Γ y ((h ^ 2 / 2) • a) (V y)‖ +
          ‖Γ y ((h ^ 2 / 2) • a) ((h ^ 2 / 2) • a)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ h * (K * M * (h ^ 2 / 2 * A)) + h * (K * (h ^ 2 / 2 * A) * M) +
          K * (h ^ 2 / 2 * A) * (h ^ 2 / 2 * A) := by gcongr
      _ = K * M * A * h ^ 3 + K * A ^ 2 / 4 * h ^ 4 := by ring
      _ ≤ K * M * A * h ^ 3 + K * A ^ 2 * h ^ 3 := by
          have h4 : K * A ^ 2 / 4 * h ^ 4 ≤ K * A ^ 2 * h ^ 3 := by
            calc K * A ^ 2 / 4 * h ^ 4 ≤ K * A ^ 2 * h ^ 4 := by
                  have : 0 ≤ K * A ^ 2 * h ^ 4 := by positivity
                  linarith
              _ ≤ K * A ^ 2 * h ^ 3 := by gcongr
          linarith
      _ = _ := by ring
  rw [← hz1, ← hz2]
  have e : γ 1 - φ h = (γ 1 - v + (1 / 2 : ℝ) • Γ y v v - y) -
      (φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y)) -
      (1 / 2 : ℝ) • (Γ y v v - (h ^ 2) • Γ y (V y) (V y)) := by
    rw [hvdef, hadef]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  rw [e]
  have hn : ‖(1 / 2 : ℝ) • (Γ y v v - (h ^ 2) • Γ y (V y) (V y))‖ ≤
      (K * M * A + K * A ^ 2) * h ^ 3 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  calc _ ≤ ‖(γ 1 - v + (1 / 2 : ℝ) • Γ y v v - y) -
        (φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y))‖ +
        ‖(1 / 2 : ℝ) • (Γ y v v - (h ^ 2) • Γ y (V y) (V y))‖ := norm_sub_le _ _
    _ ≤ ‖γ 1 - v + (1 / 2 : ℝ) • Γ y v v - y‖ +
        ‖φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y)‖ +
        ‖(1 / 2 : ℝ) • (Γ y v v - (h ^ 2) • Γ y (V y) (V y))‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ (100 * LG + 150 * K ^ 2) * s ^ 3 + LW * (M + 1) * h * h * h +
        (K * M * A + K * A ^ 2) * h ^ 3 / 2 := by gcongr
    _ = _ := by rw [hsdef]; ring

end X118w3b

theorem OMA.solution : type_of% @OMA.S_mo_358064.main :=
  ⟨fun E _ _ Γ V hΓ hV x => X118w3b.part1 E Γ V hΓ hV x, X118w3b.part2,
    fun E _ _ Γ V hΓ hV x => X118w3b.part3 E Γ V hΓ hV x⟩
