import OMAStatements.S_mo_277532

namespace OMA.S_mo_277532

open Set MeasureTheory Metric Filter
open scoped Topology NNReal ENNReal RealInnerProductSpace

private abbrev Base (n : ℕ) := Fin n → ℝ
private abbrev Chart (n : ℕ) := Base n × ℝ
private abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private lemma chart_ball {n : ℕ} {u : Base n} {t r : ℝ} :
    (u, t) ∈ ball (0 : Chart n) r ↔ u ∈ ball 0 r ∧ |t| < r := by
  simp [mem_ball]

-- The level is a Lipschitz graph, and its projection contains an open ball.
private theorem graph_patch (n : ℕ) {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (F : Chart n → ℝ) {K : ℝ≥0}
    (hF : LipschitzOnWith K F (ball 0 r))
    (hv : ∀ u t s, (u, t) ∈ ball (0 : Chart n) r →
      (u, s) ∈ ball (0 : Chart n) r → t ≤ s →
      m * (s - t) ≤ F (u, s) - F (u, t)) :
    let S := {z ∈ ball (0 : Chart n) r | F z = F 0}
    (n : ℝ≥0∞) ≤ dimH S ∧ μH[(n : ℝ)] S < ⊤ := by
  classical
  let S := {z ∈ ball (0 : Chart n) r | F z = F 0}
  let A := Prod.fst '' S
  let g := Function.invFunOn Prod.fst S
  have hg (u : Base n) (hu : u ∈ A) : g u ∈ S ∧ (g u).1 = u := by
    exact Function.invFunOn_pos hu
  have hA : A ⊆ ball (0 : Base n) r := by
    rintro u ⟨⟨v, t⟩, hz, rfl⟩
    exact (chart_ball.mp hz.1).1
  let C : ℝ≥0 := ⟨1 + (K : ℝ) / m, by positivity⟩
  have hordered (u v : Base n) (t s : ℝ) (h : t ≤ s)
      (hu : (u, t) ∈ S) (hv' : (v, s) ∈ S) :
      dist (u, t) (v, s) ≤ (C : ℝ) * dist u v := by
    have hb : (v, t) ∈ ball (0 : Chart n) r :=
      chart_ball.mpr ⟨(chart_ball.mp hv'.1).1, (chart_ball.mp hu.1).2⟩
    have hs := hv v t s hb hv'.1 h
    have hd : dist (u, t) (v, t) = dist u v := by simp [Prod.dist_eq]
    have hl := hF.dist_le_mul (u, t) hu.1 (v, t) hb
    rw [hd, Real.dist_eq] at hl
    have he : F (v, s) = F (u, t) := hv'.2.trans hu.2.symm
    rw [he] at hs
    have hs' := hs.trans ((le_abs_self _).trans hl)
    have hn : 0 ≤ dist u v := dist_nonneg
    have hc : (K : ℝ) / m * dist u v ≤ (C : ℝ) * dist u v := by
      change _ ≤ (1 + (K : ℝ) / m) * _
      nlinarith
    have ht : s - t ≤ (K : ℝ) / m * dist u v := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hs')
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), max_le_iff]
    constructor
    · change _ ≤ (1 + (K : ℝ) / m) * _
      have := div_nonneg K.coe_nonneg hm.le
      nlinarith
    · simpa only [neg_sub] using ht.trans hc
  have hall (p q : Chart n) (hp : p ∈ S) (hq : q ∈ S) :
      dist p q ≤ (C : ℝ) * dist p.1 q.1 := by
    rcases p with ⟨u, t⟩
    rcases q with ⟨v, s⟩
    rcases le_total t s with h | h
    · exact hordered u v t s h hp hq
    · simpa only [dist_comm (v, s) (u, t), dist_comm v u] using hordered v u s t h hq hp
  have hgLip : LipschitzOnWith C g A := LipschitzOnWith.of_dist_le_mul fun u hu v hv' => by
    simpa only [(hg u hu).2, (hg v hv').2] using hall (g u) (g v) (hg u hu).1 (hg v hv').1
  have himage : g '' A = S := by
    apply subset_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact (hg u hu).1
    · intro z hz
      have hu : z.1 ∈ A := mem_image_of_mem _ hz
      refine ⟨z.1, hu, dist_eq_zero.mp ?_⟩
      apply le_antisymm _ dist_nonneg
      simpa only [(hg z.1 hu).2, dist_self, mul_zero] using
        hall (g z.1) z (hg z.1 hu).1 hz
  have hAfin : μH[(n : ℝ)] A < ⊤ := by
    have hvol : (μH[(n : ℝ)] : Measure (Base n)) = volume := by
      simpa using (hausdorffMeasure_pi_real (ι := Fin n))
    rw [hvol]
    exact (measure_mono hA).trans_lt (measure_ball_lt_top (μ := volume))
  have hSfin : μH[(n : ℝ)] S < ⊤ := by
    have h := hgLip.hausdorffMeasure_image_le (Nat.cast_nonneg n)
    rw [himage, ENNReal.rpow_natCast] at h
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hAfin)
  refine ⟨?_, hSfin⟩
  let b := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith
  have hmemb (u : Base n) (hu : u ∈ ball 0 r) (t : ℝ) (ht : t ∈ Icc (-b) b) :
      (u, t) ∈ ball (0 : Chart n) r := by
    refine chart_ball.mpr ⟨hu, abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith [ht.1]
    · linarith [ht.2]
  have h0 : (0 : Base n) ∈ ball 0 r := mem_ball_self hr
  have hn : -b ∈ Icc (-b) b := left_mem_Icc.mpr (by linarith)
  have hp : b ∈ Icc (-b) b := right_mem_Icc.mpr (by linarith)
  have hz : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, hb.le⟩
  have hneg : F (0, -b) < F 0 := by
    have h := hv 0 (-b) 0 (hmemb 0 h0 (-b) hn) (hmemb 0 h0 0 hz) (by linarith)
    have hmul : 0 < m * b := mul_pos hm hb
    simp only [zero_sub, neg_neg] at h
    change F (0, -b) < F (0, 0)
    linarith
  have hpos : F 0 < F (0, b) := by
    have h := hv 0 0 b (hmemb 0 h0 0 hz) (hmemb 0 h0 b hp) hb.le
    have hmul : 0 < m * b := mul_pos hm hb
    simp only [sub_zero] at h
    change F (0, 0) < F (0, b)
    linarith
  have hcont {u : Base n} {t : ℝ} (h : (u, t) ∈ ball (0 : Chart n) r) : ContinuousAt F (u, t) :=
    hF.continuousOn.continuousAt (isOpen_ball.mem_nhds h)
  have hcl : ContinuousAt (fun u : Base n => F (u, -b)) 0 := by
    let p : Base n → Chart n := fun u => (u, -b)
    have hp : ContinuousAt p 0 := (continuous_id.prodMk continuous_const).continuousAt
    change ContinuousAt (F ∘ p) 0
    exact ContinuousAt.comp (f := p) (hcont (hmemb 0 h0 (-b) hn)) hp
  have hcr : ContinuousAt (fun u : Base n => F (u, b)) 0 := by
    let p : Base n → Chart n := fun u => (u, b)
    have hp₀ : ContinuousAt p 0 := (continuous_id.prodMk continuous_const).continuousAt
    change ContinuousAt (F ∘ p) 0
    exact ContinuousAt.comp (f := p) (hcont (hmemb 0 h0 b hp)) hp₀
  have hnear : {u : Base n | u ∈ ball 0 r ∧ F (u, -b) < F 0 ∧ F 0 < F (u, b)} ∈ 𝓝 0 :=
    (show ∀ᶠ u : Base n in 𝓝 0, u ∈ ball 0 r from ball_mem_nhds 0 hr).and
      ((hcl.eventually_lt continuousAt_const hneg).and
      (continuousAt_const.eventually_lt hcr hpos))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hnear
  have hsub : ball (0 : Base n) ε ⊆ A := by
    intro u hu
    obtain ⟨hur, hul, huh⟩ := hεs hu
    have hline : ContinuousOn (fun t => F (u, t)) (Icc (-b) b) := by
      intro t ht
      exact ((hcont (hmemb u hur t ht)).comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show -b ≤ b by linarith) hline
      (show F 0 ∈ Icc (F (u, -b)) (F (u, b)) from ⟨hul.le, huh.le⟩)
    exact ⟨(u, t), ⟨hmemb u hur t ht, he⟩, rfl⟩
  calc
    (n : ℝ≥0∞) = dimH (ball (0 : Base n) ε) := (Real.dimH_ball_pi_fin 0 hε).symm
    _ ≤ dimH A := dimH_mono hsub
    _ ≤ dimH S := LipschitzWith.prod_fst.dimH_image_le S

-- Centering the quadratic changes the convex function by an affine term.
private theorem centered_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {f : E → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ U (fun z => f z + a * ‖z‖ ^ 2)) (x : E) :
    ConvexOn ℝ U (fun z => f z + a * ‖z - x‖ ^ 2) := by
  refine ⟨hf.1, ?_⟩
  intro u hu v hv b d hb hd hbd
  have h := hf.2 hu hv hb hd hbd
  have he (z : E) : f z + a * ‖z - x‖ ^ 2 =
      (f z + a * ‖z‖ ^ 2) - (2 * a) * ⟪z, x⟫ + a * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  simp only [smul_eq_mul] at h
  simp only [he, inner_add_left, real_inner_smul_left, smul_eq_mul]
  have hconst := congrArg (fun t : ℝ => t * (a * ‖x‖ ^ 2)) hbd
  linear_combination h - hconst

-- The Lipschitz bound for the quadratic tends to zero with the radius.
private theorem quadratic_lipschitz {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : P →L[ℝ] E)
    (a r : ℝ) (hr : 0 ≤ r) :
    LipschitzOnWith ⟨2 * |a| * ‖T‖ ^ 2 * r, by positivity⟩
      (fun z => a * ‖T z‖ ^ 2) (ball 0 r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  have hz' : ‖T z‖ ≤ ‖T‖ * r := (T.le_opNorm z).trans
    (mul_le_mul_of_nonneg_left (by simpa [mem_ball, dist_zero_right] using (mem_ball_zero_iff.mp hz).le) (norm_nonneg _))
  have hw' : ‖T w‖ ≤ ‖T‖ * r := (T.le_opNorm w).trans
    (mul_le_mul_of_nonneg_left (by simpa [mem_ball, dist_zero_right] using (mem_ball_zero_iff.mp hw).le) (norm_nonneg _))
  have hd : |‖T z‖ - ‖T w‖| ≤ ‖T‖ * dist z w := by
    calc
      _ ≤ ‖T z - T w‖ := abs_norm_sub_norm_le _ _
      _ = ‖T (z - w)‖ := by rw [map_sub]
      _ ≤ _ := by simpa only [dist_eq_norm] using T.le_opNorm (z - w)
  rw [Real.dist_eq, ← mul_sub, abs_mul,
    show ‖T z‖ ^ 2 - ‖T w‖ ^ 2 = (‖T z‖ + ‖T w‖) * (‖T z‖ - ‖T w‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  change _ ≤ (2 * |a| * ‖T‖ ^ 2 * r) * dist z w
  calc
    _ ≤ |a| * ((‖T‖ * r + ‖T‖ * r) * (‖T‖ * dist z w)) := by gcongr
    _ = _ := by ring

-- A strict backward secant gap gives a uniform positive forward slope.
private theorem vertical_slopes (n : ℕ) (T : Chart n →L[ℝ] Euclid n) (a : ℝ)
    {U : Set (Chart n)} (hU : IsOpen U)
    (h0 : (0 : Chart n) ∈ U) (hneg : ((0, -1) : Chart n) ∈ U)
    {G F : Chart n → ℝ} (hg : ConvexOn ℝ U G) (hgap : G (0, -1) < G 0)
    (hF : ∀ z, F z = G z - a * ‖T z‖ ^ 2) :
    ∃ (r m : ℝ) (K : ℝ≥0), 0 < r ∧ 0 < m ∧ ball 0 r ⊆ U ∧
      LipschitzOnWith K F (ball 0 r) ∧
      ∀ u t s, (u, t) ∈ ball (0 : Chart n) r →
        (u, s) ∈ ball (0 : Chart n) r → t ≤ s →
        m * (s - t) ≤ F (u, s) - F (u, t) := by
  let Q : Chart n → ℝ := fun z => a * ‖T z‖ ^ 2
  let shift : Chart n → Chart n := fun z => z - (0, 1)
  have hshift0 : shift 0 = (0, -1) := by simp [shift, Prod.sub_def]
  have hshift : Continuous shift := continuous_id.sub continuous_const
  let δ := (G 0 - G (0, -1)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcont := hg.continuousOn hU
  have hG0 := hcont.continuousAt (hU.mem_nhds h0)
  have hGshift : ContinuousAt (G ∘ shift) 0 :=
    (hcont.continuousAt (hU.mem_nhds hneg)).comp_of_eq hshift.continuousAt hshift0
  have hdiff : ContinuousAt (fun z => G z - G (shift z)) 0 := hG0.sub hGshift
  have hnear : ∀ᶠ z in 𝓝 0, δ < G z - G (shift z) :=
    continuousAt_const.eventually_lt hdiff (by rw [hshift0]; dsimp [δ]; linarith)
  have hnearU : ∀ᶠ z in 𝓝 0, z ∈ U := hU.mem_nhds h0
  have hnearShift : ∀ᶠ z in 𝓝 0, shift z ∈ U := by
    apply hshift.continuousAt.preimage_mem_nhds
    rw [hshift0]
    exact hU.mem_nhds hneg
  obtain ⟨K, V, hV, hLip⟩ := hg.locallyLipschitzOn hU h0
  rw [hU.nhdsWithin_eq h0] at hV
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (hnearU.and (hnearShift.and (hnear.and hV)))
  let M := 2 * |a| * ‖T‖ ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let r := min R (δ / (2 * (M + 1)))
  have hr : 0 < r := lt_min hR (div_pos hδ (by positivity))
  have hrR : r ≤ R := min_le_left _ _
  have hQr : M * r ≤ δ / 2 := by
    calc
      M * r ≤ (M + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ (M + 1) * (δ / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ / 2 := by field_simp
  have hb {z : Chart n} (hz : z ∈ ball 0 r) :
      z ∈ U ∧ shift z ∈ U ∧ δ < G z - G (shift z) ∧ z ∈ V :=
    hball (ball_subset_ball hrR hz)
  let J : ℝ≥0 := ⟨M * r, mul_nonneg hM hr.le⟩
  have hQ : LipschitzOnWith J Q (ball 0 r) := quadratic_lipschitz T a r hr.le
  have hGlip : LipschitzOnWith K G (ball 0 r) := hLip.mono fun _ hz => (hb hz).2.2.2
  have hFeq : F = G - Q := funext hF
  refine ⟨r, δ / 2, K + J, hr, by positivity, fun _ hz => (hb hz).1, ?_, ?_⟩
  · rw [hFeq]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := hGlip.dist_le_mul x hx y hy
    have h2 := hQ.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h1 h2
    rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply, NNReal.coe_add,
      show G x - Q x - (G y - Q y) = (G x - G y) + -(Q x - Q y) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, add_mul]; exact add_le_add h1 h2)
  intro u t s ht hs hts
  rcases hts.eq_or_lt with rfl | hts
  · simp
  let j : ℝ →ᵃ[ℝ] Chart n :=
    { toFun := fun t => (u, t)
      linear := LinearMap.id.smulRight (0, 1)
      map_vadd' := by intro p v; ext <;> simp [add_comm] }
  have hpre : t - 1 ∈ j ⁻¹' U := by simpa [j, shift, Prod.sub_def] using (hb ht).2.1
  have hs' : s ∈ j ⁻¹' U := (hb hs).1
  have hsec := (hg.comp_affineMap j).slope_mono_adjacent hpre hs' (by linarith : t - 1 < t) hts
  change (G (u, t) - G (u, t - 1)) / (t - (t - 1)) ≤
    (G (u, s) - G (u, t)) / (s - t) at hsec
  rw [show t - (t - 1) = 1 by ring, div_one] at hsec
  have hδ' : δ < G (u, t) - G (u, t - 1) := by
    simpa [shift, Prod.sub_def] using (hb ht).2.2.1
  have hG : δ * (s - t) ≤ G (u, s) - G (u, t) :=
    (le_div_iff₀ (sub_pos.mpr hts)).mp (hδ'.le.trans hsec)
  have hQ' := hQ.dist_le_mul (u, s) hs (u, t) ht
  rw [Real.dist_eq, show dist (u, s) (u, t) = s - t by
    simp [Prod.dist_eq, Real.dist_eq, hts.le]] at hQ'
  change |Q (u, s) - Q (u, t)| ≤ (M * r) * (s - t) at hQ'
  have hbound : Q (u, s) - Q (u, t) ≤ (δ / 2) * (s - t) :=
    (le_abs_self _).trans (hQ'.trans (mul_le_mul_of_nonneg_right hQr (sub_nonneg.mpr hts.le)))
  rw [hFeq]
  change δ / 2 * (s - t) ≤ (G (u, s) - Q (u, s)) - (G (u, t) - Q (u, t))
  linarith

-- Use the descent vector as the vertical axis and its orthogonal complement as the base.
private theorem chart_exists (n : ℕ) {v : Euclid n} (hv : v ≠ 0) :
    ∃ T : Chart n ≃L[ℝ] Euclid n, T (0, 1) = v := by
  let V := ℝ ∙ v
  have hdim : Module.finrank ℝ Vᗮ = n := by
    have hs := V.finrank_add_finrank_orthogonal
    have hV : Module.finrank ℝ V = 1 := finrank_span_singleton hv
    have hn : Module.finrank ℝ (Euclid n) = n + 1 := by simp [Euclid]
    omega
  let j : Base n ≃ₗ[ℝ] Vᗮ := LinearEquiv.ofFinrankEq (Base n) Vᗮ (by
    simpa [Base, Module.finrank_fin_fun] using hdim.symm)
  let l : ℝ →ₗ[ℝ] V := (LinearMap.id.smulRight v).codRestrict V
    (fun t => V.smul_mem t (Submodule.mem_span_singleton_self v))
  have hl (t : ℝ) : (l t : Euclid n) = t • v := rfl
  have hlb : Function.Bijective l := by
    constructor
    · intro s t h
      have h' : (s - t) • v = 0 := by
        rw [sub_smul, ← hl, ← hl, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv)
    · intro z
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp z.property
      exact ⟨t, Subtype.ext ((hl t).trans ht)⟩
  let k := LinearEquiv.ofBijective l hlb
  let T := (j.prodCongr k).trans (Vᗮ.prodEquivOfIsCompl V V.isCompl_orthogonal.symm)
  refine ⟨T.toContinuousLinearEquiv, ?_⟩
  change T (0, 1) = v
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Submodule.coe_prodEquivOfIsCompl']
  simp [k, hl]

private theorem level_patch (n : ℕ) {Ω : Set (Euclid n)} (hΩ : IsOpen Ω)
    {f : Euclid n → ℝ} {a : ℝ}
    (hconv : ConvexOn ℝ Ω (fun z => f z + a * ‖z‖ ^ 2))
    {x y : Euclid n} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : f y + a * ‖y - x‖ ^ 2 < f x) :
    let L := {z ∈ Ω | f z = f x}
    ∃ V : Set (Euclid n), IsOpen V ∧ x ∈ V ∧
      (n : ℝ≥0∞) ≤ dimH (L ∩ V) ∧ μH[(n : ℝ)] (L ∩ V) < ⊤ := by
  have hne : x - y ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, sub_self, norm_zero] at hxy
    linarith
  obtain ⟨T, hT⟩ := chart_exists n hne
  let P : Chart n →ᵃ[ℝ] Euclid n :=
    { toFun := fun z => T z + x
      linear := T.toLinearEquiv
      map_vadd' := by
        intro p v
        change T (v + p) + x = T v + (T p + x)
        rw [map_add, add_assoc] }
  have hP0 : P 0 = x := by change T 0 + x = x; simp
  have hPneg : P (0, -1) = y := by
    change T (0, -1) + x = y
    rw [show ((0, -1) : Chart n) = -(0, 1) by simp, map_neg, hT, neg_sub, sub_add_cancel]
  have hPlip : LipschitzWith (1 * ‖T.toContinuousLinearMap‖₊) P :=
    (isometry_add_right x).lipschitz.comp T.lipschitz
  have hPopen : IsOpenMap P := (isOpenMap_add_right x).comp T.isOpenMap
  let U := P ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage hPlip.continuous
  have hU0 : 0 ∈ U := by change P 0 ∈ Ω; rwa [hP0]
  have hUneg : (0, -1) ∈ U := by change P (0, -1) ∈ Ω; rwa [hPneg]
  let F := f ∘ P
  let G := (fun z => f z + a * ‖z - x‖ ^ 2) ∘ P
  have hG : ConvexOn ℝ U G := (centered_convex hconv x).comp_affineMap P
  have hgap : G (0, -1) < G 0 := by
    simpa [G, hPneg, hP0] using hxy
  have hF (z : Chart n) : F z = G z - a * ‖T.toContinuousLinearMap z‖ ^ 2 := by
    change f (P z) = f (P z) + a * ‖T z + x - x‖ ^ 2 - a * ‖T z‖ ^ 2
    rw [add_sub_cancel_right, add_sub_cancel_right]
  obtain ⟨r, m, K, hr, hm, hrU, hLip, hVert⟩ :=
    vertical_slopes n T.toContinuousLinearMap a hU hU0 hUneg hG hgap hF
  let S := {z ∈ ball (0 : Chart n) r | F z = F 0}
  let V := P '' ball (0 : Chart n) r
  let L := {z ∈ Ω | f z = f x}
  obtain ⟨hDim, hFin⟩ := graph_patch n hr hm F hLip hVert
  change (n : ℝ≥0∞) ≤ dimH S at hDim
  change μH[(n : ℝ)] S < ⊤ at hFin
  have hImg : P '' S = L ∩ V := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨hrU hz.1, by simpa [F, hP0] using hz.2⟩, ⟨z, hz.1, rfl⟩⟩
    · rintro ⟨hw, z, hz, rfl⟩
      exact ⟨z, ⟨hz, by simpa [F, hP0] using hw.2⟩, rfl⟩
  have hDimImg : dimH (P '' S) = dimH S := by
    change dimH ((fun z => T z + x) '' S) = _
    rw [← image_image (fun w : Euclid n => w + x) T S,
      (isometry_add_right x).dimH_image, T.dimH_image]
  refine ⟨V, hPopen _ isOpen_ball, ⟨0, mem_ball_self hr, hP0⟩, ?_, ?_⟩
  · rwa [← hImg, hDimImg]
  · rw [← hImg]
    have h := hPlip.hausdorffMeasure_image_le (Nat.cast_nonneg n) S
    rw [ENNReal.rpow_natCast] at h
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hFin)

-- Use a countable subcover to turn the local upper bounds into a global dimension bound.
private theorem all_levels (n : ℕ) (Ω : Set (Euclid n))
    (f : Euclid n → ℝ) (a : ℝ) (hΩ : IsOpen Ω)
    (hconv : ConvexOn ℝ Ω (fun x => f x + a * ‖x‖ ^ 2))
    (hno : ∀ x ∈ Ω, ∃ y ∈ Ω, f y + a * ‖y - x‖ ^ 2 < f x) (c : ℝ) :
    let L := {z ∈ Ω | f z = c}
    (L.Nonempty → dimH L = n) ∧
      (∀ x ∈ Ω, ∃ r > 0, μH[(n : ℝ)] (L ∩ ball x r) < ⊤) := by
  classical
  let L := {z ∈ Ω | f z = c}
  have hp (x : L) : ∃ V : Set (Euclid n), IsOpen V ∧ (x : Euclid n) ∈ V ∧
      (n : ℝ≥0∞) ≤ dimH (L ∩ V) ∧ μH[(n : ℝ)] (L ∩ V) < ⊤ := by
    obtain ⟨y, hy, hxy⟩ := hno x x.property.1
    simpa only [x.property.2] using level_patch n hΩ hconv x.property.1 hy hxy
  choose V hVo hVx hVd hVm using hp
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hLower : (n : ℝ≥0∞) ≤ dimH L := (hVd ⟨x, hx⟩).trans (dimH_mono inter_subset_left)
    apply le_antisymm _ hLower
    obtain ⟨I, hI, hCover⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
    have hL : L = ⋃ i ∈ I, L ∩ V i := by
      ext z
      constructor
      · intro hz
        have hu : z ∈ ⋃ i, V i := mem_iUnion.mpr ⟨⟨z, hz⟩, hVx _⟩
        rw [← hCover] at hu
        obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.mp hu
        exact mem_iUnion₂.mpr ⟨i, hi, hz, hz'⟩
      · intro hz
        obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.mp hz
        exact hz'.1
    rw [hL, dimH_bUnion hI]
    exact iSup₂_le fun i _ => by
      simpa using (dimH_le_of_hausdorffMeasure_ne_top (d := (n : ℝ≥0))
        (by simpa using (hVm i).ne))
  · intro x hx
    by_cases hxc : f x = c
    · let z : L := ⟨x, hx, hxc⟩
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp ((hVo z).mem_nhds (hVx z))
      exact ⟨r, hr, (measure_mono (inter_subset_inter_right L hrV)).trans_lt (hVm z)⟩
    · have hf : ContinuousOn f Ω := by
        have hq : Continuous (fun z : Euclid n => a * ‖z‖ ^ 2) :=
          continuous_const.mul (continuous_norm.pow 2)
        have h := (hconv.continuousOn hΩ).sub hq.continuousOn
        have he : (fun z => f z + a * ‖z‖ ^ 2) - (fun z => a * ‖z‖ ^ 2) = f := by
          funext z
          exact add_sub_cancel_right _ _
        rwa [he] at h
      have hn : {z | f z ≠ c} ∈ 𝓝 x :=
        (hf.continuousAt (hΩ.mem_nhds hx)).preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds hxc)
      obtain ⟨r, hr, hrn⟩ := Metric.mem_nhds_iff.mp hn
      refine ⟨r, hr, ?_⟩
      have hEmpty : L ∩ ball x r = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun z hz => hrn hz.2 hz.1.2)
      change μH[(n : ℝ)] (L ∩ ball x r) < ⊤
      rw [hEmpty, measure_empty]
      exact ENNReal.zero_lt_top

end OMA.S_mo_277532

theorem OMA.solution : type_of% @OMA.S_mo_277532.main :=
  OMA.S_mo_277532.all_levels
