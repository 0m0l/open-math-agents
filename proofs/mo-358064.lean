import OMAStatements.S_mo_358064

namespace OMA.Aux_euler
open Set Metric
open OMA.S_mo_358064

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma boot {g : ℝ → ℝ} {a b ρ : ℝ} (hg : ContinuousOn g (Icc a b))
    (hstep : ∀ t ∈ Icc a b, (∀ u ∈ Ico a t, g u < ρ) → g t < ρ) :
    ∀ t ∈ Icc a b, g t < ρ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₀, ht₀, hgt₀⟩ := hcon
  have hcl : IsClosed (Icc a b ∩ g ⁻¹' Ici ρ) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : (Icc a b ∩ g ⁻¹' Ici ρ).Nonempty := ⟨t₀, ht₀, hgt₀⟩
  have hbdd : BddBelow (Icc a b ∩ g ⁻¹' Ici ρ) := ⟨a, fun s hs => hs.1.1⟩
  have hmem := hcl.csInf_mem hne hbdd
  have hlt := hstep _ hmem.1 (fun u hu => by
    by_contra hnot
    push_neg at hnot
    have : u ∈ Icc a b ∩ g ⁻¹' Ici ρ := ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hnot⟩
    exact absurd (csInf_le hbdd this) (not_le.mpr hu.2))
  exact absurd hmem.2 (not_le.mpr hlt)

lemma mvt {f f' : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (bound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ C) : ‖f b - f a‖ ≤ C * (b - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (hf x hx).hasDerivWithinAt) bound b
    ⟨hab, le_rfl⟩

lemma loc_bound {F : Type*} [NormedAddCommGroup F] {f : E → F} {x : E} (hf : ContinuousAt f x) :
    ∃ r > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, dist z x < r → ‖f z‖ ≤ B := by
  have h1 : ∀ᶠ z in nhds x, ‖f z‖ < ‖f x‖ + 1 :=
    hf.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h1
  exact ⟨r, hr, ‖f x‖ + 1, by positivity, fun z hz => (hb hz).le⟩

lemma loc_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b, dist a x < r → dist b x < r → ‖f a - f b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨K, s, hs, hl⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, K, K.2, fun a b ha hb => ?_⟩
  have := hl.dist_le_mul a (hrs ha) b (hrs hb)
  simpa [dist_eq_norm] using this

lemma geo_main (Γ : E → E →L[ℝ] E →L[ℝ] E) {γ dγ : ℝ → E} (hγ : IsGeodesicOn01 Γ γ dγ)
    {x y w : E} {r M ρ : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hM : ∀ z, dist z x < r → ‖Γ z‖ ≤ M)
    (hρr : ρ ≤ r / 2) (hMρ : M * ρ ≤ 1 / 2) (hy : dist y x < r / 2) (hw : ‖w‖ ≤ ρ / 4)
    (h0 : γ 0 = y) (hd0 : dγ 0 = w) :
    ∀ t ∈ Icc (0:ℝ) 1, dist (γ t) x < r ∧ ‖γ t - y‖ ≤ 2 * ‖w‖ ∧ ‖dγ t‖ ≤ 2 * ‖w‖ ∧
      ‖dγ t - w‖ ≤ 4 * M * ‖w‖ ^ 2 := by
  have hdγ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt dγ (-(Γ (γ t) (dγ t) (dγ t))) t :=
    fun t ht => (hγ t ht).2
  have hγd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt γ (dγ t) t := fun t ht => (hγ t ht).1
  have hcont : ContinuousOn (fun t => ‖dγ t‖) (Icc 0 1) :=
    fun t ht => ((hdγ t ht).continuousAt.norm).continuousWithinAt
  have pos : ∀ t ∈ Icc (0:ℝ) 1, ∀ B, (∀ u ∈ Ico 0 t, ‖dγ u‖ ≤ B) → ‖γ t - y‖ ≤ B * t := by
    intro t ht B hB
    have := mvt ht.1 (fun s hs => hγd s ⟨hs.1, hs.2.trans ht.2⟩) hB
    simpa [h0] using this
  have opb : ∀ u, ‖-(Γ (γ u) (dγ u) (dγ u))‖ ≤ ‖Γ (γ u)‖ * ‖dγ u‖ * ‖dγ u‖ := fun u => by
    rw [norm_neg]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
  have conf : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t‖ < ρ := by
    apply boot hcont
    intro t ht hist
    have hball : ∀ u ∈ Ico 0 t, dist (γ u) x < r := by
      intro u hu
      have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le.trans ht.2⟩
      have := pos u hu1 ρ (fun s hs => (hist s ⟨hs.1, hs.2.trans hu.2⟩).le)
      have h1 : ‖γ u - y‖ ≤ ρ := by nlinarith [hu1.2, hu1.1]
      calc dist (γ u) x ≤ dist (γ u) y + dist y x := dist_triangle _ _ _
        _ < r := by rw [dist_eq_norm]; linarith
    have hb : ∀ u ∈ Ico 0 t, ‖-(Γ (γ u) (dγ u) (dγ u))‖ ≤ ρ / 2 := by
      intro u hu
      have hdu := (hist u hu).le
      have hΓ := hM _ (hball u hu)
      calc ‖-(Γ (γ u) (dγ u) (dγ u))‖ ≤ ‖Γ (γ u)‖ * ‖dγ u‖ * ‖dγ u‖ := opb u
        _ ≤ M * ρ * ρ := by
          have := norm_nonneg (dγ u)
          have := norm_nonneg (Γ (γ u))
          gcongr
        _ ≤ ρ / 2 := by nlinarith
    have := mvt ht.1 (fun s hs => hdγ s ⟨hs.1, hs.2.trans ht.2⟩) hb
    rw [hd0] at this
    calc ‖dγ t‖ = ‖(dγ t - w) + w‖ := by simp
      _ ≤ ‖dγ t - w‖ + ‖w‖ := norm_add_le _ _
      _ < ρ := by nlinarith [ht.2, ht.1]
  have hballall : ∀ t ∈ Icc (0:ℝ) 1, dist (γ t) x < r := by
    intro t ht
    have := pos t ht ρ (fun s hs => (conf s ⟨hs.1, hs.2.le.trans ht.2⟩).le)
    have h1 : ‖γ t - y‖ ≤ ρ := by nlinarith [ht.2, ht.1]
    calc dist (γ t) x ≤ dist (γ t) y + dist y x := dist_triangle _ _ _
      _ < r := by rw [dist_eq_norm]; linarith
  have hgr : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t‖ ≤ 2 * ‖w‖ := by
    have hc : ContinuousOn dγ (Icc 0 1) := fun t ht => (hdγ t ht).continuousAt.continuousWithinAt
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := dγ)
      (f' := fun t => -(Γ (γ t) (dγ t) (dγ t))) (δ := ‖w‖) (K := 1 / 2) (ε := 0) (a := 0) (b := 1)
      hc (fun x hx => (hdγ x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) (by rw [hd0])
      (fun u hu => by
        have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
        have h1 := hM _ (hballall u hu1)
        have h2 := conf u hu1
        have := opb u
        have h3 : ‖Γ (γ u)‖ * ‖dγ u‖ * ‖dγ u‖ ≤ M * ρ * ‖dγ u‖ := by
          have := norm_nonneg (dγ u)
          have := norm_nonneg (Γ (γ u))
          gcongr
        nlinarith [norm_nonneg (dγ u)])
    intro t ht
    have h := this t ht
    rw [gronwallBound_ε0] at h
    have hex : Real.exp (1 / 2 * (t - 0)) ≤ 2 := by
      have h1 : Real.exp (1 / 2 * (t - 0)) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
      have h3 : (1:ℝ) / (1 - 1 / 2) = 2 := by norm_num
      linarith
    nlinarith [norm_nonneg w]
  intro t ht
  refine ⟨hballall t ht, ?_, hgr t ht, ?_⟩
  · have := pos t ht (2 * ‖w‖) (fun s hs => hgr s ⟨hs.1, hs.2.le.trans ht.2⟩)
    nlinarith [norm_nonneg w, ht.2, ht.1]
  · have := mvt (f := dγ) (C := M * (2 * ‖w‖) ^ 2) ht.1
      (fun s hs => hdγ s ⟨hs.1, hs.2.trans ht.2⟩) (fun u hu => by
        have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le.trans ht.2⟩
        have h1 := hM _ (hballall u hu1)
        have h2 := hgr u hu1
        calc ‖-(Γ (γ u) (dγ u) (dγ u))‖ ≤ ‖Γ (γ u)‖ * ‖dγ u‖ * ‖dγ u‖ := opb u
          _ ≤ M * (2 * ‖w‖) * (2 * ‖w‖) := by
            have := norm_nonneg (dγ u)
            have := norm_nonneg (Γ (γ u))
            gcongr
          _ = M * (2 * ‖w‖) ^ 2 := by ring)
    rw [hd0] at this
    have hm := mul_nonneg hM0 (sq_nonneg ‖w‖)
    nlinarith [mul_nonneg hm (sub_nonneg.2 ht.2)]


lemma mul3_le {p q r p' q' r' : ℝ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (r0 : 0 ≤ r) : p * q * r ≤ p' * q' * r' :=
  mul_le_mul (mul_le_mul hp hq q0 (p0.trans hp)) hr r0 (mul_nonneg (p0.trans hp) (q0.trans hq))

lemma hd_lin (c : E) (t : ℝ) : HasDerivAt (fun s : ℝ => s • c) c t := by
  simpa using (hasDerivAt_id t).smul_const c

lemma hd_sq (c : E) (t : ℝ) : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) • c) (t • c) t := by
  have h : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    refine this.congr_deriv ?_
    first | (norm_num; done) | (norm_num; ring) | ring | simp
  exact h.smul_const c

lemma key_id (h : ℝ) (z₁ z₂ y u D G P : E) :
    z₁ - z₂ = (z₁ - y - (u + (h ^ 2 / 2) • (D + G)) + (1 / 2 : ℝ) • P) -
      (1 / 2 : ℝ) • (P - h ^ 2 • G) - (z₂ - y - u - (h ^ 2 / 2) • D) := by
  module

lemma geo_est1 (Γ : E → E →L[ℝ] E →L[ℝ] E) {γ dγ : ℝ → E} (hγ : IsGeodesicOn01 Γ γ dγ)
    {x y w : E} {r M ρ : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hM : ∀ z, dist z x < r → ‖Γ z‖ ≤ M)
    (hρr : ρ ≤ r / 2) (hMρ : M * ρ ≤ 1 / 2) (hy : dist y x < r / 2) (hw : ‖w‖ ≤ ρ / 4)
    (h0 : γ 0 = y) (hd0 : dγ 0 = w) : ‖γ 1 - y - w‖ ≤ 4 * M * ‖w‖ ^ 2 := by
  have hm := geo_main Γ hγ hρ hM0 hM hρr hMρ hy hw h0 hd0
  have := mvt (f := fun t : ℝ => γ t - t • w) (f' := fun t => dγ t - w) (C := 4 * M * ‖w‖ ^ 2)
    zero_le_one (fun t ht => (hγ t ht).1.sub (hd_lin w t))
    (fun t ht => (hm t ⟨ht.1, ht.2.le⟩).2.2.2)
  have e : γ 1 - y - w = (γ 1 - (1:ℝ) • w) - (γ 0 - (0:ℝ) • w) := by
    rw [h0]; module
  rw [e]
  calc _ ≤ 4 * M * ‖w‖ ^ 2 * (1 - 0) := this
    _ = _ := by ring

lemma geo_third (Γ : E → E →L[ℝ] E →L[ℝ] E) {γ dγ : ℝ → E} (hγ : IsGeodesicOn01 Γ γ dγ)
    {x y w : E} {r M LΓ ρ : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ LΓ)
    (hM : ∀ z, dist z x < r → ‖Γ z‖ ≤ M)
    (hLip : ∀ a b, dist a x < r → dist b x < r → ‖Γ a - Γ b‖ ≤ LΓ * ‖a - b‖)
    (hρr : ρ ≤ r / 2) (hMρ : M * ρ ≤ 1 / 2) (hy : dist y x < r / 2) (hw : ‖w‖ ≤ ρ / 4)
    (h0 : γ 0 = y) (hd0 : dγ 0 = w) :
    ‖γ 1 - y - w + (1 / 2 : ℝ) • Γ y w w‖ ≤ (8 * LΓ + 12 * M ^ 2) * ‖w‖ ^ 3 := by
  have hm := geo_main Γ hγ hρ hM0 hM hρr hMρ hy hw h0 hd0
  have hyr : dist y x < r := by linarith
  have hΓy := hM y hyr
  have hCn : 0 ≤ (8 * LΓ + 12 * M ^ 2) * ‖w‖ ^ 3 := by positivity
  have hχ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => dγ s - w + s • Γ y w w)
      (-(Γ (γ t) (dγ t) (dγ t)) + Γ y w w) t :=
    fun t ht => ((hγ t ht).2.sub_const w).add (hd_lin (Γ y w w) t)
  have hbound : ∀ u ∈ Icc (0:ℝ) 1,
      ‖-(Γ (γ u) (dγ u) (dγ u)) + Γ y w w‖ ≤ (8 * LΓ + 12 * M ^ 2) * ‖w‖ ^ 3 := by
    intro u hu
    obtain ⟨hb, hg, hd, hdw⟩ := hm u hu
    have e : -(Γ (γ u) (dγ u) (dγ u)) + Γ y w w =
        -(((Γ (γ u) - Γ y) (dγ u)) (dγ u) + Γ y (dγ u - w) (dγ u) + Γ y w (dγ u - w)) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    have hLp : ‖Γ (γ u) - Γ y‖ ≤ LΓ * (2 * ‖w‖) :=
      (hLip _ _ hb hyr).trans (by gcongr)
    have n0 := norm_nonneg w
    have n1 : ‖((Γ (γ u) - Γ y) (dγ u)) (dγ u)‖ ≤ LΓ * (2 * ‖w‖) * (2 * ‖w‖) * (2 * ‖w‖) := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have := norm_nonneg (dγ u)
      have := norm_nonneg (Γ (γ u) - Γ y)
      gcongr
    have n2 : ‖Γ y (dγ u - w) (dγ u)‖ ≤ M * (4 * M * ‖w‖ ^ 2) * (2 * ‖w‖) := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have := norm_nonneg (dγ u)
      have := norm_nonneg (dγ u - w)
      gcongr
    have n3 : ‖Γ y w (dγ u - w)‖ ≤ M * ‖w‖ * (4 * M * ‖w‖ ^ 2) := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have := norm_nonneg (dγ u - w)
      gcongr
    rw [e, norm_neg]
    calc _ ≤ _ := norm_add₃_le
      _ ≤ LΓ * (2 * ‖w‖) * (2 * ‖w‖) * (2 * ‖w‖) + M * (4 * M * ‖w‖ ^ 2) * (2 * ‖w‖) +
          M * ‖w‖ * (4 * M * ‖w‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hχ0 : ∀ t ∈ Icc (0:ℝ) 1, ‖dγ t - w + t • Γ y w w‖ ≤ (8 * LΓ + 12 * M ^ 2) * ‖w‖ ^ 3 := by
    intro t ht
    have := mvt (f := fun s => dγ s - w + s • Γ y w w)
      (f' := fun t => -(Γ (γ t) (dγ t) (dγ t)) + Γ y w w)
      (C := (8 * LΓ + 12 * M ^ 2) * ‖w‖ ^ 3) ht.1
      (fun s hs => hχ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun u hu => hbound u ⟨hu.1, hu.2.le.trans ht.2⟩)
    have e0 : dγ 0 - w + (0:ℝ) • Γ y w w = 0 := by rw [hd0]; simp
    simp only [e0, sub_zero] at this
    refine this.trans ?_
    nlinarith [ht.2, ht.1]
  have hψ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => γ s - s • w + (s ^ 2 / 2) • Γ y w w)
      (dγ t - w + t • Γ y w w) t :=
    fun t ht => ((hγ t ht).1.sub (hd_lin w t)).add (hd_sq _ t)
  have := mvt (C := (8 * LΓ + 12 * M ^ 2) * ‖w‖ ^ 3) zero_le_one hψ
    (fun t ht => hχ0 t ⟨ht.1, ht.2.le⟩)
  have e : γ 1 - y - w + (1 / 2 : ℝ) • Γ y w w =
      (γ 1 - (1:ℝ) • w + ((1:ℝ) ^ 2 / 2) • Γ y w w) -
        (γ 0 - (0:ℝ) • w + ((0:ℝ) ^ 2 / 2) • Γ y w w) := by
    rw [h0]; module
  rw [e]
  calc _ ≤ _ * (1 - 0) := this
    _ = _ := by ring

lemma flow_conf (V : E → E) {φ : ℝ → E} {x y : E} {r K h : ℝ}
    (hV : ∀ z, dist z x < r → ‖V z‖ ≤ K) (hy : dist y x < r / 2) (hh : 0 ≤ h)
    (hKh : K * h < r / 2) (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt φ (V (φ t)) t) :
    ∀ t ∈ Icc (0:ℝ) h, dist (φ t) x < r ∧ ‖φ t - y‖ ≤ K * t := by
  have hcont : ContinuousOn (fun t => ‖φ t - y‖) (Icc 0 h) :=
    fun t ht => (((hφ t ht).continuousAt.sub continuousAt_const).norm).continuousWithinAt
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push_neg at hneg
    have := hV y (by linarith [dist_nonneg (x := y) (y := x)] : dist y x < r)
    have := norm_nonneg (V y)
    linarith
  have conf : ∀ t ∈ Icc (0:ℝ) h, ‖φ t - y‖ < r / 2 := by
    apply boot hcont
    intro t ht hist
    have hb : ∀ u ∈ Ico 0 t, ‖V (φ u)‖ ≤ K := by
      intro u hu
      apply hV
      calc dist (φ u) x ≤ dist (φ u) y + dist y x := dist_triangle _ _ _
        _ < r := by rw [dist_eq_norm]; linarith [hist u hu]
    have := mvt ht.1 (fun s hs => hφ s ⟨hs.1, hs.2.trans ht.2⟩) hb
    rw [h0] at this
    calc ‖φ t - y‖ ≤ K * (t - 0) := this
      _ ≤ K * h := by gcongr; linarith [ht.2]
      _ < r / 2 := hKh
  have hball : ∀ t ∈ Icc (0:ℝ) h, dist (φ t) x < r := by
    intro t ht
    calc dist (φ t) x ≤ dist (φ t) y + dist y x := dist_triangle _ _ _
      _ < r := by rw [dist_eq_norm]; linarith [conf t ht]
  intro t ht
  refine ⟨hball t ht, ?_⟩
  have := mvt ht.1 (fun s hs => hφ s ⟨hs.1, hs.2.trans ht.2⟩) (C := K)
    (fun u hu => hV _ (hball u ⟨hu.1, hu.2.le.trans ht.2⟩))
  rw [h0, sub_zero] at this
  exact this

lemma flow_est1 (V : E → E) {φ : ℝ → E} {x y : E} {r K L h : ℝ} (hL : 0 ≤ L)
    (hV : ∀ z, dist z x < r → ‖V z‖ ≤ K)
    (hLip : ∀ a b, dist a x < r → dist b x < r → ‖V a - V b‖ ≤ L * ‖a - b‖)
    (hy : dist y x < r / 2) (hh : 0 ≤ h)
    (hKh : K * h < r / 2) (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt φ (V (φ t)) t) :
    ‖φ h - y - h • V y‖ ≤ L * K * h ^ 2 := by
  have hc := flow_conf V hV hy hh hKh h0 hφ
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push_neg at hneg
    have := hV y (by linarith [dist_nonneg (x := y) (y := x)] : dist y x < r)
    have := norm_nonneg (V y)
    linarith
  have hyr : dist y x < r := by linarith [dist_nonneg (x := y) (y := x)]
  have hd : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s : ℝ => φ s - s • V y) (V (φ t) - V y) t :=
    fun t ht => (hφ t ht).sub (hd_lin (V y) t)
  have := mvt (f := fun s : ℝ => φ s - s • V y) (f' := fun t => V (φ t) - V y) (C := L * K * h) hh
    hd (fun u hu => by
      have hu1 : u ∈ Icc (0:ℝ) h := ⟨hu.1, hu.2.le⟩
      obtain ⟨hb, hn⟩ := hc u hu1
      have := hLip _ _ hb hyr
      calc ‖V (φ u) - V y‖ ≤ L * ‖φ u - y‖ := this
        _ ≤ L * (K * h) := by
          apply mul_le_mul_of_nonneg_left _ hL
          exact hn.trans (by nlinarith [hu.2, hu.1])
        _ = L * K * h := by ring)
  have e : φ h - y - h • V y = (φ h - h • V y) - (φ 0 - (0:ℝ) • V y) := by
    rw [h0]; module
  rw [e]
  calc _ ≤ L * K * h * (h - 0) := this
    _ = _ := by ring

lemma taylor1 (V : E → E) (hVd : ∀ z, HasFDerivAt V (fderiv ℝ V z) z) {x y z : E} {r L₂ : ℝ}
    (hL0 : 0 ≤ L₂)
    (hL : ∀ a b, dist a x < r → dist b x < r → ‖fderiv ℝ V a - fderiv ℝ V b‖ ≤ L₂ * ‖a - b‖)
    (hy : dist y x < r) (hz : dist z x < r) :
    ‖V z - V y - fderiv ℝ V y (z - y)‖ ≤ L₂ * ‖z - y‖ ^ 2 := by
  set s : Set E := closedBall y ‖z - y‖ ∩ ball x r with hs
  have hcv : Convex ℝ s := (convex_closedBall _ _).inter (convex_ball _ _)
  have hys : y ∈ s := ⟨by simp, hy⟩
  have hzs : z ∈ s := ⟨by simp [dist_eq_norm], hz⟩
  have := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => V w - fderiv ℝ V y w) (f' := fun w => fderiv ℝ V w - fderiv ℝ V y)
    (C := L₂ * ‖z - y‖)
    (fun w _ => ((hVd w).sub (fderiv ℝ V y).hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => by
      have h1 := hL w y hw.2 hy
      have h2 : ‖w - y‖ ≤ ‖z - y‖ := by
        have := hw.1
        rwa [mem_closedBall, dist_eq_norm] at this
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL0)) hys hzs
  have e : V z - V y - fderiv ℝ V y (z - y) = (V z - fderiv ℝ V y z) - (V y - fderiv ℝ V y y) := by
    simp only [map_sub]; abel
  rw [e]
  calc _ ≤ _ := this
    _ = _ := by ring

lemma flow_est2 (V : E → E) (hVd : ∀ z, HasFDerivAt V (fderiv ℝ V z) z) {φ : ℝ → E} {x y : E}
    {r K L B L₂ h : ℝ} (hL0 : 0 ≤ L) (hB0 : 0 ≤ B) (hL₂0 : 0 ≤ L₂)
    (hV : ∀ z, dist z x < r → ‖V z‖ ≤ K)
    (hLip : ∀ a b, dist a x < r → dist b x < r → ‖V a - V b‖ ≤ L * ‖a - b‖)
    (hD : ∀ z, dist z x < r → ‖fderiv ℝ V z‖ ≤ B)
    (hLip2 : ∀ a b, dist a x < r → dist b x < r →
      ‖fderiv ℝ V a - fderiv ℝ V b‖ ≤ L₂ * ‖a - b‖)
    (hy : dist y x < r / 2) (hh : 0 ≤ h)
    (hKh : K * h < r / 2) (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt φ (V (φ t)) t) :
    ‖φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y)‖ ≤ (L₂ * K ^ 2 + B * L * K) * h ^ 3 := by
  have hc := flow_conf V hV hy hh hKh h0 hφ
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push_neg at hneg
    have := hV y (by linarith [dist_nonneg (x := y) (y := x)] : dist y x < r)
    have := norm_nonneg (V y)
    linarith
  have hyr : dist y x < r := by linarith [dist_nonneg (x := y) (y := x)]
  have hψ : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt
      (fun s : ℝ => φ s - y - s • V y - (s ^ 2 / 2) • fderiv ℝ V y (V y))
      (V (φ t) - V y - t • fderiv ℝ V y (V y)) t :=
    fun t ht => (((hφ t ht).sub_const y).sub (hd_lin (V y) t)).sub (hd_sq _ t)
  have := mvt (f := fun s : ℝ => φ s - y - s • V y - (s ^ 2 / 2) • fderiv ℝ V y (V y))
    (f' := fun t => V (φ t) - V y - t • fderiv ℝ V y (V y))
    (C := (L₂ * K ^ 2 + B * L * K) * h ^ 2) hh hψ (fun u hu => by
      have hu1 : u ∈ Icc (0:ℝ) h := ⟨hu.1, hu.2.le⟩
      obtain ⟨hb, hn⟩ := hc u hu1
      have e : V (φ u) - V y - u • fderiv ℝ V y (V y) =
          (V (φ u) - V y - fderiv ℝ V y (φ u - y)) +
            fderiv ℝ V y (φ u - y - u • V y) := by
        simp only [map_sub, map_smul]; abel
      have hKu : K * u < r / 2 := lt_of_le_of_lt (by nlinarith [hu.1, hu.2]) hKh
      have h1 := taylor1 V hVd hL₂0 hLip2 hyr hb
      have h2 := flow_est1 V (h := u) hL0 hV hLip hy hu.1 hKu h0
        (fun t ht => hφ t ⟨ht.1, ht.2.trans hu.2.le⟩)
      have h3 : ‖fderiv ℝ V y (φ u - y - u • V y)‖ ≤ B * (L * K * u ^ 2) :=
        ((fderiv ℝ V y).le_opNorm _).trans
          (mul_le_mul (hD y hyr) h2 (norm_nonneg _) hB0)
      have hu0 := hu.1
      have huh := hu.2.le
      have hn' : ‖φ u - y‖ ≤ K * h := hn.trans (by nlinarith)
      have h4 : L₂ * ‖φ u - y‖ ^ 2 ≤ L₂ * K ^ 2 * h ^ 2 := by
        have : ‖φ u - y‖ ^ 2 ≤ (K * h) ^ 2 := by
          gcongr
        nlinarith [mul_le_mul_of_nonneg_left this hL₂0]
      have h5 : B * (L * K * u ^ 2) ≤ B * L * K * h ^ 2 := by
        have : u ^ 2 ≤ h ^ 2 := by gcongr
        have hBLK : 0 ≤ B * L * K := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hBLK]
      rw [e]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (L₂ * K ^ 2 + B * L * K) * h ^ 2 := by nlinarith)
  have e : φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y) =
      (φ h - y - h • V y - (h ^ 2 / 2) • fderiv ℝ V y (V y)) -
        (φ 0 - y - (0:ℝ) • V y - ((0:ℝ) ^ 2 / 2) • fderiv ℝ V y (V y)) := by
    rw [h0]; module
  rw [e]
  calc _ ≤ _ * (h - 0) := this
    _ = _ := by ring


lemma part1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (hΓ : Continuous Γ) (hV : ContDiff ℝ 1 V) (x : E) :
    ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
      ∀ z₁ z₂ : E, IsExpValue Γ y (h • V y) z₁ → IsFlowValue V y h z₂ →
        ‖z₁ - z₂‖ ≤ C * h ^ 2 := by
  obtain ⟨r₁, hr₁, M, hM0, hM⟩ := loc_bound (F := E →L[ℝ] E →L[ℝ] E) (hΓ.continuousAt (x := x))
  obtain ⟨r₂, hr₂, K, hK0, hK⟩ := loc_bound (hV.continuous.continuousAt (x := x))
  obtain ⟨r₃, hr₃, L, hL0, hL⟩ := loc_lip (hV.contDiffAt (x := x))
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ :=
    ⟨min r₁ (min r₂ r₃), by simp [hr₁, hr₂, hr₃], by simp, by simp, by simp⟩
  have hMr : ∀ z, dist z x < r → ‖Γ z‖ ≤ M := fun z hz => hM z (lt_of_lt_of_le hz hr1)
  have hKr : ∀ z, dist z x < r → ‖V z‖ ≤ K := fun z hz => hK z (lt_of_lt_of_le hz hr2)
  have hLr : ∀ a b, dist a x < r → dist b x < r → ‖V a - V b‖ ≤ L * ‖a - b‖ :=
    fun a b ha hb => hL a b (lt_of_lt_of_le ha hr3) (lt_of_lt_of_le hb hr3)
  obtain ⟨ρ, hρ0, hρr, hMρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r / 2 ∧ M * ρ ≤ 1 / 2 := by
    refine ⟨min (r / 2) (1 / (2 * (M + 1))), by positivity, min_le_left _ _, ?_⟩
    calc M * min (r / 2) (1 / (2 * (M + 1))) ≤ M * (1 / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  obtain ⟨δ, hδ0, hδr, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r / 2 ∧ δ * (4 * (K + 1)) ≤ ρ := by
    refine ⟨min (r / 2) (ρ / (4 * (K + 1))), by positivity, min_le_left _ _, ?_⟩
    calc min (r / 2) (ρ / (4 * (K + 1))) * (4 * (K + 1)) ≤ ρ / (4 * (K + 1)) * (4 * (K + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ρ := by field_simp
  refine ⟨δ, hδ0, 4 * M * K ^ 2 + L * K, ?_⟩
  intro y hy h hh0 hhδ z₁ z₂ hz₁ hz₂
  obtain ⟨γ, dγ, hγ0, hd0, hgeo, hγ1⟩ := hz₁
  obtain ⟨φ, hφ0, hφ, hφh⟩ := hz₂
  have hy2 : dist y x < r / 2 := lt_of_lt_of_le hy hδr
  have hyr : dist y x < r := by linarith
  have hKh : K * h ≤ ρ / 4 := by nlinarith
  have hKh2 : K * h < r / 2 := by nlinarith
  have hw : ‖h • V y‖ ≤ h * K := by
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    exact mul_le_mul_of_nonneg_left (hKr y hyr) hh0.le
  have e1 := geo_est1 Γ hgeo hρ0 hM0 hMr hρr hMρ hy2 (hw.trans (by linarith)) hγ0 hd0
  have e2 := flow_est1 V hL0 hKr hLr hy2 hh0.le hKh2 hφ0 hφ
  have e : z₁ - z₂ = (γ 1 - y - h • V y) - (φ h - y - h • V y) := by
    rw [← hγ1, ← hφh]; abel
  rw [e]
  have hn := norm_nonneg (h • V y)
  have hw2 : ‖h • V y‖ ^ 2 ≤ (h * K) ^ 2 := by gcongr
  calc _ ≤ ‖γ 1 - y - h • V y‖ + ‖φ h - y - h • V y‖ := norm_sub_le _ _
    _ ≤ 4 * M * (h * K) ^ 2 + L * K * h ^ 2 := by
        have := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ 4 * M)
        linarith
    _ = _ := by ring

lemma part2 (h : ℝ) (hh : 0 < h) (z₁ z₂ : ℝ)
    (h₁ : IsExpValue (fun _ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 (h • (fun x : ℝ => x) 1) z₁)
    (h₂ : IsFlowValue (fun x : ℝ => x) 1 h z₂) : h ^ 2 / 2 ≤ ‖z₁ - z₂‖ := by
  obtain ⟨γ, dγ, hγ0, hd0, hg, hγ1⟩ := h₁
  obtain ⟨φ, hφ0, hφ, hφh⟩ := h₂
  have hd0' : dγ 0 = h := by simpa using hd0
  have hdd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt dγ 0 t := fun t ht => by
    simpa using (hg t ht).2
  have hd : ∀ t ∈ Icc (0:ℝ) 1, dγ t = h := by
    intro t ht
    have := mvt (f := dγ) (f' := fun _ => 0) (C := 0) ht.1 (fun s hs => hdd s ⟨hs.1, hs.2.trans ht.2⟩) (fun _ _ => by simp)
    have h2 : dγ t - dγ 0 = 0 := norm_le_zero_iff.1 (by simpa using this)
    rw [hd0'] at h2
    linarith
  have hz1 : z₁ = 1 + h := by
    have := mvt (f := fun s : ℝ => γ s - s • h) (f' := fun t => dγ t - h) (C := 0) zero_le_one
      (fun t ht => (hg t ht).1.sub (hd_lin h t))
      (fun u hu => by rw [hd u ⟨hu.1, hu.2.le⟩]; simp)
    have h2 : γ 1 - (1:ℝ) • h - (γ 0 - (0:ℝ) • h) = 0 := norm_le_zero_iff.1 (by simpa using this)
    rw [hγ0] at h2
    simp at h2
    rw [← hγ1]
    linarith
  have hf : ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s => φ s * Real.exp (-s)) 0 t := fun t ht => by
    have := (hφ t ht).mul ((hasDerivAt_neg t).exp)
    refine this.congr_deriv ?_
    first | (simp; done) | (simp; ring) | ring
  have hz2 : z₂ = Real.exp h := by
    have := mvt (f := fun s => φ s * Real.exp (-s)) (f' := fun _ => 0) (C := 0) hh.le hf
      (fun _ _ => by simp)
    have h2 : φ h * Real.exp (-h) - φ 0 * Real.exp (-0) = 0 := norm_le_zero_iff.1 (by simpa using this)
    rw [hφ0] at h2
    simp at h2
    rw [← hφh]
    calc φ h = φ h * Real.exp (-h) * Real.exp h := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp h := by rw [show φ h * Real.exp (-h) = 1 by linarith, one_mul]
  rw [hz1, hz2, Real.norm_eq_abs]
  have := Real.quadratic_le_exp_of_nonneg hh.le
  calc h ^ 2 / 2 ≤ -(1 + h - Real.exp h) := by linarith
    _ ≤ _ := neg_le_abs _

set_option maxHeartbeats 1600000 in
lemma part3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (hΓ : ContDiff ℝ 1 Γ) (hV : ContDiff ℝ 2 V) (x : E) :
    ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ → ∀ z₁ z₂ : E,
      IsExpValue Γ y (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))) z₁ →
      IsFlowValue V y h z₂ → ‖z₁ - z₂‖ ≤ C * h ^ 3 := by
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  have hVd : ∀ z, HasFDerivAt V (fderiv ℝ V z) z :=
    fun z => (hV1.differentiable (by norm_num) z).hasFDerivAt
  obtain ⟨r₁, hr₁, M, hM0, hM⟩ := loc_bound (F := E →L[ℝ] E →L[ℝ] E) (hΓ.continuous.continuousAt (x := x))
  obtain ⟨r₂, hr₂, LΓ, hLΓ0, hLΓ⟩ := loc_lip (hΓ.contDiffAt (x := x))
  obtain ⟨r₃, hr₃, K, hK0, hK⟩ := loc_bound (hV.continuous.continuousAt (x := x))
  obtain ⟨r₄, hr₄, L, hL0, hL⟩ := loc_lip (hV1.contDiffAt (x := x))
  obtain ⟨r₅, hr₅, B, hB0, hB⟩ := loc_bound (F := E →L[ℝ] E) (hD1.continuous.continuousAt (x := x))
  obtain ⟨r₆, hr₆, L₂, hL₂0, hL₂⟩ := loc_lip (hD1.contDiffAt (x := x))
  obtain ⟨r, hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧
      r ≤ r₄ ∧ r ≤ r₅ ∧ r ≤ r₆ :=
    ⟨min r₁ (min r₂ (min r₃ (min r₄ (min r₅ r₆)))), by simp [hr₁, hr₂, hr₃, hr₄, hr₅, hr₆],
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hMr : ∀ z, dist z x < r → ‖Γ z‖ ≤ M := fun z hz => hM z (lt_of_lt_of_le hz hr1)
  have hLΓr : ∀ a b, dist a x < r → dist b x < r → ‖Γ a - Γ b‖ ≤ LΓ * ‖a - b‖ :=
    fun a b ha hb => hLΓ a b (lt_of_lt_of_le ha hr2) (lt_of_lt_of_le hb hr2)
  have hKr : ∀ z, dist z x < r → ‖V z‖ ≤ K := fun z hz => hK z (lt_of_lt_of_le hz hr3)
  have hLr : ∀ a b, dist a x < r → dist b x < r → ‖V a - V b‖ ≤ L * ‖a - b‖ :=
    fun a b ha hb => hL a b (lt_of_lt_of_le ha hr4) (lt_of_lt_of_le hb hr4)
  have hBr : ∀ z, dist z x < r → ‖fderiv ℝ V z‖ ≤ B := fun z hz => hB z (lt_of_lt_of_le hz hr5)
  have hL₂r : ∀ a b, dist a x < r → dist b x < r →
      ‖fderiv ℝ V a - fderiv ℝ V b‖ ≤ L₂ * ‖a - b‖ :=
    fun a b ha hb => hL₂ a b (lt_of_lt_of_le ha hr6) (lt_of_lt_of_le hb hr6)
  obtain ⟨ρ, hρ0, hρr, hMρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r / 2 ∧ M * ρ ≤ 1 / 2 := by
    refine ⟨min (r / 2) (1 / (2 * (M + 1))), by positivity, min_le_left _ _, ?_⟩
    calc M * min (r / 2) (1 / (2 * (M + 1))) ≤ M * (1 / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  set Ab : ℝ := B * K + M * K ^ 2 with hAb
  set K₂ : ℝ := K + Ab + 1 with hK₂
  have hAb0 : 0 ≤ Ab := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  obtain ⟨δ, hδ0, hδ1, hδr, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ r / 2 ∧ δ * (4 * K₂) ≤ ρ := by
    refine ⟨min 1 (min (r / 2) (ρ / (4 * K₂))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    calc min 1 (min (r / 2) (ρ / (4 * K₂))) * (4 * K₂) ≤ ρ / (4 * K₂) * (4 * K₂) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = ρ := by field_simp
  refine ⟨δ, hδ0, (8 * LΓ + 12 * M ^ 2) * K₂ ^ 3 + M * Ab * (K₂ + K) / 4 +
    (L₂ * K ^ 2 + B * L * K), ?_⟩
  intro y hy h hh0 hhδ z₁ z₂ hz₁ hz₂
  obtain ⟨γ, dγ, hγ0, hd0, hgeo, hγ1⟩ := hz₁
  obtain ⟨φ, hφ0, hφ, hφh⟩ := hz₂
  have hy2 : dist y x < r / 2 := lt_of_lt_of_le hy hδr
  have hyr : dist y x < r := by linarith
  have hh1 : h ≤ 1 := hhδ.trans hδ1
  have hhK : K₂ * h ≤ ρ / 4 := by nlinarith
  have hKK : K ≤ K₂ := by linarith
  have hKh2 : K * h < r / 2 := by nlinarith
  set G : E := Γ y (V y) (V y) with hG
  set D : E := fderiv ℝ V y (V y) with hD
  have hDn : ‖D‖ ≤ B * K := ((fderiv ℝ V y).le_opNorm _).trans
    (mul_le_mul (hBr y hyr) (hKr y hyr) (norm_nonneg _) hB0)
  have hGn : ‖G‖ ≤ M * K ^ 2 := by
    have := ContinuousLinearMap.le_opNorm₂ (Γ y) (V y) (V y)
    have h1 := hMr y hyr
    have h2 := hKr y hyr
    have h3 := norm_nonneg (V y)
    calc ‖G‖ ≤ ‖Γ y‖ * ‖V y‖ * ‖V y‖ := this
      _ ≤ M * K * K := by gcongr
      _ = M * K ^ 2 := by ring
  have hAn : ‖D + G‖ ≤ Ab := (norm_add_le _ _).trans (add_le_add hDn hGn)
  obtain ⟨w, hw⟩ : ∃ w : E, w = h • V y + (h ^ 2 / 2) • (D + G) := ⟨_, rfl⟩
  rw [← hw] at hd0
  have hVn : ‖h • V y‖ ≤ h * K := by
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    exact mul_le_mul_of_nonneg_left (hKr y hyr) hh0.le
  have hwu : w - h • V y = (h ^ 2 / 2) • (D + G) := by rw [hw]; abel
  have hwun : ‖w - h • V y‖ ≤ h ^ 2 / 2 * Ab := by
    rw [hwu, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hAn (by positivity)
  have hwn : ‖w‖ ≤ K₂ * h := by
    have h1 : ‖w‖ ≤ ‖h • V y‖ + ‖w - h • V y‖ := by
      calc ‖w‖ = ‖h • V y + (w - h • V y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h2 : h ^ 2 / 2 * Ab ≤ h * Ab :=
      mul_le_mul_of_nonneg_right (by nlinarith) hAb0
    have hK₂' : K₂ * h = K * h + Ab * h + h := by rw [hK₂]; ring
    linarith
  have hwρ : ‖w‖ ≤ ρ / 4 := hwn.trans hhK
  have e1 := geo_third Γ hgeo hρ0 hM0 hLΓ0 hMr hLΓr hρr hMρ hy2 hwρ hγ0 hd0
  have e3 := flow_est2 V hVd hL0 hB0 hL₂0 hKr hLr hBr hL₂r hy2 hh0.le hKh2 hφ0 hφ
  have hu : Γ y (h • V y) (h • V y) = h ^ 2 • G := by
    simp [hG, smul_smul, pow_two]
  have hΓy := hMr y hyr
  have e2 : ‖(1 / 2 : ℝ) • (Γ y w w - h ^ 2 • G)‖ ≤ M * Ab * (K₂ + K) / 4 * h ^ 3 := by
    rw [← hu, norm_smul]
    have dec : Γ y w w - Γ y (h • V y) (h • V y) =
        Γ y (w - h • V y) w + Γ y (h • V y) (w - h • V y) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [dec]
    have n1 : ‖Γ y (w - h • V y) w‖ ≤ M * (h ^ 2 / 2 * Ab) * (K₂ * h) := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      exact mul3_le hΓy hwun hwn (norm_nonneg (Γ y)) (norm_nonneg _) (norm_nonneg _)
    have n2 : ‖Γ y (h • V y) (w - h • V y)‖ ≤ M * (h * K) * (h ^ 2 / 2 * Ab) := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      exact mul3_le hΓy hVn hwun (norm_nonneg (Γ y)) (norm_nonneg _) (norm_nonneg _)
    have n3 := (norm_add_le (Γ y (w - h • V y) w) (Γ y (h • V y) (w - h • V y)))
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    linarith
  have e : z₁ - z₂ = (z₁ - y - w + (1 / 2 : ℝ) • Γ y w w) - (1 / 2 : ℝ) • (Γ y w w - h ^ 2 • G)
      - (z₂ - y - h • V y - (h ^ 2 / 2) • D) := by
    have := key_id h z₁ z₂ y (h • V y) D G (Γ y w w)
    rw [← hw] at this
    exact this
  rw [hγ1] at e1
  have hw3 : ‖w‖ ^ 3 ≤ (K₂ * h) ^ 3 := by gcongr
  have hc3 : 0 ≤ 8 * LΓ + 12 * M ^ 2 := by positivity
  have f1 := e1.trans (mul_le_mul_of_nonneg_left hw3 hc3)
  rw [e]
  have t1 := norm_sub_le ((z₁ - y - w + (1 / 2 : ℝ) • Γ y w w) -
    (1 / 2 : ℝ) • (Γ y w w - h ^ 2 • G)) (z₂ - y - h • V y - (h ^ 2 / 2) • D)
  have t2 := norm_sub_le (z₁ - y - w + (1 / 2 : ℝ) • Γ y w w) ((1 / 2 : ℝ) • (Γ y w w - h ^ 2 • G))
  have e3' : ‖z₂ - y - h • V y - (h ^ 2 / 2) • D‖ ≤ (L₂ * K ^ 2 + B * L * K) * h ^ 3 := by
    rw [← hφh]; exact e3
  have : (8 * LΓ + 12 * M ^ 2) * (K₂ * h) ^ 3 = (8 * LΓ + 12 * M ^ 2) * K₂ ^ 3 * h ^ 3 := by ring
  linarith

end
end OMA.Aux_euler

theorem OMA.solution : type_of% @OMA.S_mo_358064.main :=
  ⟨fun E _ _ Γ V hΓ hV x => OMA.Aux_euler.part1 Γ V hΓ hV x,
   fun h hh z₁ z₂ h₁ h₂ => OMA.Aux_euler.part2 h hh z₁ z₂ h₁ h₂,
   fun E _ _ Γ V hΓ hV x => OMA.Aux_euler.part3 Γ V hΓ hV x⟩
