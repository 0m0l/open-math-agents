import OMAReductions.R_arxiv_2210_13935_R1

-- Vendored from the proved root proofs/arxiv-2210.13935.lean (PR 296289, merged 2026-12-17T16:21:16Z)
-- for step R1.H2. Root text verbatim up to its final OMA.solution; R1.H2 is the membership
-- conjunct already proved there as the private lemma pulledSpeed_mem_densityWaveSpeeds
-- (same hypotheses; the root conclusion is IsLeast, whose first component is membership).
-- Problem: Pulled, pushed or failed: the demographic impact of a gene drive can change the nature of its spatial spread
-- Upstream: formal-conjectures statements/arxiv-2210.13935.lean:0 (declaration OMA.S_arxiv_2210_13935.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2210_13935 Filter Topology

private lemma neg_of_deriv_le_ray (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a c : ℝ) (hc : 0 < c)
    (h : ∀ z, a ≤ z → deriv f z ≤ -c) : ∃ z, a ≤ z ∧ f z < 0 := by
  have hnn : 0 ≤ |f a| / c := by positivity
  refine ⟨a + (|f a| / c + 1), by linarith, ?_⟩
  have key := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici a) (f := f)
    hf.continuous.continuousOn hf.differentiableOn (C := -c)
    (fun x hx => h x (by rw [interior_Ici] at hx; exact hx.le)) a Set.self_mem_Ici
    (a + (|f a| / c + 1)) (by simp only [Set.mem_Ici]; linarith) (by linarith)
  have e : -c * (a + (|f a| / c + 1) - a) = -|f a| - c := by field_simp; ring
  rw [e] at key
  have := le_abs_self (f a)
  linarith

private lemma tendsto_perCapitaGrowth (timing : Timing) (r c s h : ℝ) (nD nW : ℝ → ℝ)
    (tD : Tendsto nD atTop (𝓝 0)) (tW : Tendsto nW atTop (𝓝 1)) :
    Tendsto (fun z => ((r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) *
      (aD timing c s h * nD z + bD timing c s h * nW z) - 1) atTop
      (𝓝 (linearGrowth timing c s h)) := by
  have hn : Tendsto (fun z => nD z + nW z) atTop (𝓝 1) := by simpa using tD.add tW
  have h1 : Tendsto (fun z => (r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) atTop (𝓝 1) := by
    have := (((hn.const_sub 1).const_mul r).add_const 1).div hn one_ne_zero
    rw [show (r * (1 - 1) + 1) / 1 = (1 : ℝ) by norm_num] at this
    exact this
  have h2 : Tendsto (fun z => aD timing c s h * nD z + bD timing c s h * nW z) atTop
      (𝓝 (bD timing c s h)) := by
    simpa using (tD.const_mul (aD timing c s h)).add (tW.const_mul (bD timing c s h))
  have := (h1.mul h2).sub_const 1
  simpa [linearGrowth] using this

private lemma no_nonpos_speed_densityWave (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ)
    (hg : 0 < linearGrowth timing c s h) (hv : v ≤ 0) :
    ¬ IsDensityWave timing r c s h v nD nW := by
  rintro ⟨cD, -, hpos, -, -, hode, -, -, -, tD, tW⟩
  have hq := tendsto_perCapitaGrowth timing r c s h nD nW tD tW
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (hq.eventually (lt_mem_nhds hg))
  have d1 : Differentiable ℝ nD := cD.differentiable (by norm_num)
  have d2 : Differentiable ℝ (deriv nD) := cD.differentiable_deriv_two
  set φ : ℝ → ℝ := fun z => deriv nD z * Real.exp (v * z) with hφ
  have dφ : Differentiable ℝ φ := fun z => (d2 z).mul (((differentiableAt_id).const_mul v).exp)
  have hderiv : ∀ z, deriv φ z = Real.exp (v * z) * (deriv (deriv nD) z + v * deriv nD z) := by
    intro z
    have h1 : HasDerivAt (fun z => Real.exp (v * z)) (Real.exp (v * z) * v) z := by
      simpa using ((hasDerivAt_id z).const_mul v).exp
    have h2 : HasDerivAt φ (deriv (deriv nD) z * Real.exp (v * z) +
        deriv nD z * (Real.exp (v * z) * v)) z := (d2 z).hasDerivAt.mul h1
    rw [h2.deriv]; ring
  have hneg : ∀ z, Z ≤ z → deriv φ z < 0 := by
    intro z hz
    rw [hderiv]
    have h1 := hode z
    have h2 := hZ z hz
    have h3 := (hpos z).1
    simp only [reactD] at h1
    have : deriv (deriv nD) z + v * deriv nD z < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) this
  have anti : StrictAntiOn φ (Set.Ici Z) :=
    strictAntiOn_of_deriv_neg (convex_Ici Z) dφ.continuous.continuousOn
      (fun x hx => hneg x (by rw [interior_Ici] at hx; exact hx.le))
  by_cases hcase : ∃ z0, Z ≤ z0 ∧ deriv nD z0 ≤ 0
  · obtain ⟨z0, hz0, hd0⟩ := hcase
    have hφ0 : φ z0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0 (Real.exp_pos _).le
    have hφ1 : φ (z0 + 1) < 0 :=
      lt_of_lt_of_le (anti hz0 (by simp only [Set.mem_Ici]; linarith) (by linarith)) hφ0
    have hd1 : deriv nD (z0 + 1) < 0 := by
      by_contra hcon
      exact absurd hφ1 (not_lt.2 (mul_nonneg (not_lt.1 hcon) (Real.exp_pos _).le))
    obtain ⟨z, hz, hzneg⟩ := neg_of_deriv_le_ray nD d1 (z0 + 1) (-deriv nD (z0 + 1)) (by linarith) (by
      intro z hz
      have hle : φ z ≤ φ (z0 + 1) := anti.antitoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; linarith) hz
      simp only [hφ] at hle
      have he : Real.exp (v * z) ≤ Real.exp (v * (z0 + 1)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hp := Real.exp_pos (v * z)
      have hdz : deriv nD z < 0 := by
        by_contra hcon
        have : 0 ≤ deriv nD z * Real.exp (v * z) := mul_nonneg (not_lt.1 hcon) hp.le
        have : deriv nD (z0 + 1) * Real.exp (v * (z0 + 1)) < 0 :=
          mul_neg_of_neg_of_pos hd1 (Real.exp_pos _)
        linarith
      rw [neg_neg]
      by_contra hcon
      have hcon' : deriv nD (z0 + 1) < deriv nD z := not_le.1 hcon
      nlinarith [Real.exp_pos (v * (z0 + 1))])
    exact absurd hzneg (not_lt.2 (hpos z).1.le)
  · simp only [not_exists, not_and, not_le] at hcase
    have mono : MonotoneOn nD (Set.Ici Z) :=
      monotoneOn_of_deriv_nonneg (convex_Ici Z) d1.continuous.continuousOn d1.differentiableOn
        (fun x hx => (hcase x (by rw [interior_Ici] at hx; exact hx.le)).le)
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (tD.eventually (gt_mem_nhds (hpos Z).1))
    have h1 := hY (max Y Z) (le_max_left _ _)
    have h2 := mono Set.self_mem_Ici (by simp only [Set.mem_Ici]; exact le_max_right _ _)
      (le_max_right Y Z)
    linarith

private lemma no_subcritical_speed_densityWave (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ)
    (hv2 : v ^ 2 < 4 * linearGrowth timing c s h) :
    ¬ IsDensityWave timing r c s h v nD nW := by
  rintro ⟨cD, -, hpos, -, -, hode, -, -, -, tD, tW⟩
  have hq := tendsto_perCapitaGrowth timing r c s h nD nW tD tW
  set g := linearGrowth timing c s h with hgdef
  set δ : ℝ := (g - v ^ 2 / 4) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    (hq.eventually (lt_mem_nhds (show v ^ 2 / 4 + δ < g by rw [hδ]; linarith)))
  have d1 : Differentiable ℝ nD := cD.differentiable (by norm_num)
  have d2 : Differentiable ℝ (deriv nD) := cD.differentiable_deriv_two
  set ψ : ℝ → ℝ := fun z => Real.exp (v / 2 * z) * nD z with hψ
  set ψ1 : ℝ → ℝ := fun z => Real.exp (v / 2 * z) * (deriv nD z + v / 2 * nD z) with hψ1
  have he : ∀ z, HasDerivAt (fun z => Real.exp (v / 2 * z)) (Real.exp (v / 2 * z) * (v / 2)) z := by
    intro z
    simpa using ((hasDerivAt_id z).const_mul (v / 2)).exp
  have hd : ∀ z, HasDerivAt ψ (ψ1 z) z := by
    intro z
    have := (he z).mul (d1 z).hasDerivAt
    have e : ψ1 z = Real.exp (v / 2 * z) * (v / 2) * nD z + Real.exp (v / 2 * z) * deriv nD z := by
      show Real.exp (v / 2 * z) * (deriv nD z + v / 2 * nD z) = _
      ring
    rw [e]; exact this
  have hd' : ∀ z, HasDerivAt ψ1 (-((((r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) *
      (aD timing c s h * nD z + bD timing c s h * nW z) - 1) - v ^ 2 / 4) * ψ z) z := by
    intro z
    have := (he z).mul (((d2 z).hasDerivAt).add (((d1 z).hasDerivAt).const_mul (v / 2)))
    have h1 := hode z
    simp only [reactD] at h1
    have e : -((((r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) *
        (aD timing c s h * nD z + bD timing c s h * nW z) - 1) - v ^ 2 / 4) * ψ z =
        Real.exp (v / 2 * z) * (v / 2) * (deriv nD z + v / 2 * nD z) +
        Real.exp (v / 2 * z) * (deriv (deriv nD) z + v / 2 * deriv nD z) := by
      show -((((r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) *
        (aD timing c s h * nD z + bD timing c s h * nW z) - 1) - v ^ 2 / 4) *
        (Real.exp (v / 2 * z) * nD z) = _
      linear_combination (Real.exp (v / 2 * z)) * h1
    rw [e]; exact this
  have dψ : Differentiable ℝ ψ := fun z => (hd z).differentiableAt
  have dψ1 : Differentiable ℝ ψ1 := fun z => (hd' z).differentiableAt
  have ψpos : ∀ z, 0 < ψ z := fun z => mul_pos (Real.exp_pos _) (hpos z).1
  have hle : ∀ z, Z ≤ z → deriv ψ1 z ≤ -δ * ψ z := by
    intro z hz
    rw [(hd' z).deriv]
    have := hZ z hz
    have := ψpos z
    nlinarith
  have anti : StrictAntiOn ψ1 (Set.Ici Z) :=
    strictAntiOn_of_deriv_neg (convex_Ici Z) dψ1.continuous.continuousOn
      (fun x hx => by
        rw [interior_Ici] at hx
        have := hle x hx.le
        have := ψpos x
        nlinarith)
  have hA : ∀ z, Z ≤ z → 0 < ψ1 z := by
    intro z0 hz0
    by_contra hcon
    have h0 : ψ1 z0 ≤ 0 := not_lt.1 hcon
    have h1 : ψ1 (z0 + 1) < 0 :=
      lt_of_lt_of_le (anti hz0 (by simp only [Set.mem_Ici]; linarith) (by linarith)) h0
    obtain ⟨z, -, hzneg⟩ := neg_of_deriv_le_ray ψ dψ (z0 + 1) (-ψ1 (z0 + 1)) (by linarith) (by
      intro z hz
      rw [(hd z).deriv, neg_neg]
      exact anti.antitoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; linarith) hz)
    exact absurd hzneg (not_lt.2 (ψpos z).le)
  have mono : MonotoneOn ψ (Set.Ici Z) :=
    monotoneOn_of_deriv_nonneg (convex_Ici Z) dψ.continuous.continuousOn dψ.differentiableOn
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact (hA x hx.le).le)
  obtain ⟨z, hz, hzneg⟩ := neg_of_deriv_le_ray ψ1 dψ1 Z (δ * ψ Z) (mul_pos hδpos (ψpos Z)) (by
    intro z hz
    have h1 := hle z hz
    have h2 : ψ Z ≤ ψ z := mono Set.self_mem_Ici hz hz
    nlinarith)
  exact absurd hzneg (not_lt.2 (hA z hz).le)

private lemma pulledSpeed_le_of_isDensityWave (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ)
    (hg : 0 < linearGrowth timing c s h) (hw : IsDensityWave timing r c s h v nD nW) :
    pulledSpeed timing c s h ≤ v := by
  by_contra hlt
  have hlt' : v < pulledSpeed timing c s h := lt_of_not_ge hlt
  by_cases hv : v ≤ 0
  · exact no_nonpos_speed_densityWave timing r c s h v nD nW hg hv hw
  · have hvpos : 0 < v := lt_of_not_ge hv
    have hv2 : v ^ 2 < (pulledSpeed timing c s h) ^ 2 := by
      nlinarith
    have hp2 : (pulledSpeed timing c s h) ^ 2 = 4 * linearGrowth timing c s h := by
      unfold pulledSpeed
      rw [mul_pow, Real.sq_sqrt hg.le]
      norm_num
    rw [hp2] at hv2
    exact no_subcritical_speed_densityWave timing r c s h v nD nW hv2 hw

namespace CriticalWave

open Set Metric
open scoped NNReal

noncomputable section

-- The four coordinates are p, w = -p', n and m = n'/n. We first build a global
-- flow by clipping the arguments of the vector field to a compact box. The
-- selected trajectory stays in the box, where the original equations hold.
private abbrev State := Fin 4 → ℝ

private structure Flow (f : State → State) where
  run : State → ℝ → State
  init : ∀ x, run x 0 = x
  vel : ∀ x t, HasDerivAt (run x) (f (run x t)) t
  shift : ∀ x t s, run (run x t) s = run x (s + t)
  dep : ∀ t, Continuous (fun x => run x t)

private theorem globalTrajectory {f : State → State} {K L : ℝ≥0}
    (hk : LipschitzWith K f) (hl : ∀ x, ‖f x‖ ≤ L) (x : State) :
    ∃ u : ℝ → State, u 0 = x ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  have loc (r : ℝ) : ∃ u : ℝ → State, u 0 = x ∧
      ∀ t, |t| < |r| + 1 → HasDerivAt u (f (u t)) t := by
    let a := |r| + 1
    have ha : 0 < a := by unfold a; positivity
    let o : Icc (-a) a := ⟨0, by constructor <;> linarith⟩
    have hp : IsPicardLindelof (fun _ => f) o x ⟨L*a, by positivity⟩ 0 L K := by
      refine ⟨fun _ _ => hk.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ y _ => hl y, ?_⟩
      simp [o]
      exact le_rfl
    obtain ⟨u, h, d⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨u, h, fun t ht => ?_⟩
    have hta : t ∈ Ioo (-a) a := abs_lt.mp ht
    exact (d t (Ioo_subset_Icc_self hta)).hasDerivAt (Icc_mem_nhds hta.1 hta.2)
  choose u h d using loc
  refine ⟨fun t => u t t, h 0, fun t => (d t t (by linarith)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds (show -(|t| + 1) < t by linarith [neg_abs_le t])
    (show t < |t| + 1 by linarith [le_abs_self t])] with s hs
  let a := min (|s|+1) (|t|+1)
  have ha : 0 < a := by unfold a; positivity
  have eq : EqOn (u s) (u t) (Ioo (-a) a) :=
    ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
      (fun _ _ => hk.lipschitzOnWith) (t₀ := 0) ⟨by linarith, ha⟩
      (fun z hz => ⟨d s z (lt_min_iff.mp (show |z| < a from abs_lt.mpr hz)).1, trivial⟩)
      (fun z hz => ⟨d t z (lt_min_iff.mp (show |z| < a from abs_lt.mpr hz)).2, trivial⟩)
      ((h s).trans (h t).symm)
  exact eq (abs_lt.mp (lt_min (by linarith) (abs_lt.mpr hs)))

private theorem trajectoryDist {f : State → State} {K : ℝ≥0}
    (hk : LipschitzWith K f) {u w : ℝ → State}
    (du : ∀ t, HasDerivAt u (f (u t)) t) (dw : ∀ t, HasDerivAt w (f (w t)) t)
    (t : ℝ) (ht : 0 ≤ t) :
    dist (u t) (w t) ≤ dist (u 0) (w 0) * Real.exp (K * t) := by
  simpa using dist_le_of_trajectories_ODE (v := fun _ => f) (a := 0) (b := t)
    (fun _ => hk) (HasDerivAt.continuousOn fun z _ => du z)
    (fun z _ => (du z).hasDerivWithinAt) (HasDerivAt.continuousOn fun z _ => dw z)
    (fun z _ => (dw z).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩

private theorem hasFlow {f : State → State} {K L : ℝ≥0}
    (hk : LipschitzWith K f) (hl : ∀ x, ‖f x‖ ≤ L) : Nonempty (Flow f) := by
  choose u h d using globalTrajectory hk hl
  have bound {a b : ℝ → State} (da : ∀ t, HasDerivAt a (f (a t)) t)
      (db : ∀ t, HasDerivAt b (f (b t)) t) (t : ℝ) :
      dist (a t) (b t) ≤ dist (a 0) (b 0) * Real.exp (K * |t|) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      exact trajectoryDist hk da db t ht
    have rev {c : ℝ → State} (dc : ∀ z, HasDerivAt c (f (c z)) z) (z : ℝ) :
        HasDerivAt (fun y => c (-y)) (-f (c (-z))) z := by
      simpa [Function.comp_def] using (dc (-z)).scomp z (hasDerivAt_neg z)
    simpa [abs_of_nonpos ht] using trajectoryDist (f := -f) hk.neg
      (rev da) (rev db) (-t) (by linarith)
  refine ⟨u, h, d, ?_, ?_⟩
  · intro x t s
    have e := bound (d (u x t)) (b := fun z => u x (z+t))
      (fun z => (d x (z+t)).comp_add_const z t) s
    simpa [h, dist_le_zero] using e
  · intro t
    apply LipschitzWith.continuous (K := ⟨Real.exp (K * |t|), (Real.exp_pos _).le⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (u x t) (u y t) ≤ Real.exp (K * |t|) * dist x y
    simpa [h, mul_comm] using bound (d x) (d y) t

private def cut (b x : ℝ) := min (max x 0) b

private theorem cut_mem {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : cut b x ∈ Icc 0 b :=
  ⟨le_min (le_max_right _ _) hb, min_le_right _ _⟩

private theorem cut_eq {b x : ℝ} (h : x ∈ Icc 0 b) : cut b x = x := by
  rw [cut, max_eq_left h.1, min_eq_left h.2]

private theorem cut_flow (b : State) (hb : 0 ≤ b) (f : State → State)
    (hf : ContDiff ℝ 1 f) : Nonempty (Flow (fun x => f (fun i => cut (b i) (x i)))) := by
  let C : State → State := fun x i => cut (b i) (x i)
  have hC (x) : C x ∈ Icc 0 b :=
    ⟨fun i => (cut_mem (hb i) (x i)).1, fun i => (cut_mem (hb i) (x i)).2⟩
  have hdist (x y) : dist (C x) (C y) ≤ dist x y := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    apply le_trans _ (dist_le_pi_dist x y i)
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [C, cut]
    apply le_trans _ (abs_max_sub_max_le_abs (x i) (y i) 0)
    generalize max (x i) 0 = a
    generalize max (y i) 0 = d
    rw [abs_le]
    have := le_abs_self (a - d)
    have := neg_abs_le (a - d)
    constructor <;> simp only [min_def] <;> split_ifs <;> linarith
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := 0) (b := b)) hf.locallyLipschitz.locallyLipschitzOn
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  apply hasFlow (K := K) (L := L.toNNReal)
  · exact LipschitzWith.of_dist_le_mul fun x y =>
      (hK.dist_le_mul _ (hC x) _ (hC y)).trans
        (mul_le_mul_of_nonneg_left (hdist x y) K.coe_nonneg)
  · exact fun x => (hL _ (hC x)).trans (Real.le_coe_toNNReal _)

private lemma fall {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, 0 < f z → ∃ d, HasDerivAt f d z ∧ d ≤ 0)
    (hb : 0 < f b) : f b ≤ f a := by
  by_contra! h
  let S := {z | z ∈ Icc a b ∧ f z ≤ max (f a) 0}
  have cl : IsClosed S := isClosed_Icc.isClosed_le hc continuousOn_const
  have hs := cl.isGreatest_csSup ⟨a, ⟨le_rfl, hab⟩, le_max_left _ _⟩
    ⟨b, fun z hz => hz.1.2⟩
  set u := sSup S
  have hu : u ∈ Icc a b ∧ f u ≤ max (f a) 0 := hs.1
  have hub : u ≤ b := hu.1.2
  have aux : ∀ z ∈ Ioo u b, ∃ d, HasDerivAt f d z ∧ d ≤ 0 := by
    intro z hz
    have hz' : z ∈ Ioo a b := ⟨hu.1.1.trans_lt hz.1, hz.2⟩
    apply hd z hz'
    exact lt_of_not_ge fun hn => hz.1.not_ge (hs.2
      (show z ∈ S from ⟨Ioo_subset_Icc_self hz', hn.trans (le_max_right _ _)⟩))
  have ha : AntitoneOn f (Icc u b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hu.1.1))
    · rw [interior_Icc]
      exact fun z hz => (aux z hz).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      obtain ⟨d, h1, h2⟩ := aux z hz
      rwa [h1.deriv]
  exact (max_lt h hb).not_ge ((ha (left_mem_Icc.mpr hub) (right_mem_Icc.mpr hub) hub).trans hu.2)

private lemma barrier {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hd : ∀ z ∈ Ioo a b, 0 < f z → ∃ d, HasDerivAt f d z ∧ d ≤ 0) :
    f b ≤ 0 :=
  le_of_not_gt fun hb => hb.not_ge ((fall hab hc hd hb).trans ha)

private lemma expBound {u : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hc : Continuous u) (hd : ∀ z ∈ Ioo a b, ∃ d, HasDerivAt u d z ∧ d ≤ k * u z) :
    u b * Real.exp (-k * b) ≤ u a * Real.exp (-k * a) := by
  let y := fun z => u z * Real.exp (-k * z)
  have aux (z) (hz : z ∈ Ioo a b) : ∃ d, HasDerivAt y d z ∧ d ≤ 0 := by
    obtain ⟨d, du, h⟩ := hd z hz
    have he : HasDerivAt (fun x => Real.exp (-k*x)) (Real.exp (-k*z)*(-k)) z := by
      simpa using ((hasDerivAt_id' z).const_mul (-k)).exp
    exact ⟨_, du.mul he, by linarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-k*z)).le]⟩
  have ha : AntitoneOn y (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (show Continuous y by unfold y; fun_prop).continuousOn
    · rw [interior_Icc]
      exact fun z hz => (aux z hz).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      obtain ⟨d, h1, h2⟩ := aux z hz
      rwa [h1.deriv]
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma firstZero {u : ℝ → ℝ} {a b : ℝ} (hc : Continuous u) (hab : a ≤ b)
    (ha : 0 < u a) (hb : u b ≤ 0) :
    ∃ z, a < z ∧ z ≤ b ∧ u z ≤ 0 ∧ ∀ x ∈ Ico a z, 0 < u x := by
  let S := {t | t ∈ Icc a b ∧ u t ≤ 0}
  have cl : IsClosed S := isClosed_Icc.isClosed_le hc.continuousOn continuousOn_const
  have hs := cl.isLeast_csInf ⟨b, ⟨hab, le_rfl⟩, hb⟩ ⟨a, fun _ h => h.1.1⟩
  have h : sInf S ∈ Icc a b ∧ u (sInf S) ≤ 0 := hs.1
  refine ⟨sInf S, lt_of_le_of_ne h.1.1 (fun he => ha.not_ge (he.symm ▸ h.2)), h.1.2, h.2,
    fun x hx => lt_of_not_ge fun hn => hx.2.not_ge (hs.2 ?_)⟩
  exact ⟨⟨hx.1, hx.2.le.trans h.1.2⟩, hn⟩

private structure Model where
  P : ℝ
  v : ℝ
  r : ℝ
  F : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  hp : 0 < P
  hP : P ≤ 1
  hv : 0 < v
  hr : 0 < r
  cF : ContDiff ℝ 1 F
  cf : ContDiff ℝ 1 f
  F0 : F 0 = 1
  Fpos : ∀ p ∈ Icc 0 P, 0 < F p
  Flt : ∀ p ∈ Ioc 0 P, F p < 1
  Fdec : AntitoneOn F (Icc 0 P)
  fg : ∀ p ∈ Icc 0 P, f p = F p * g p
  g0 : g 0 = 0
  gP : g P = 0
  gpos : ∀ p ∈ Ioo 0 P, 0 < g p
  dg : ∀ p ∈ Icc 0 P, ∃ d, HasDerivAt g d p ∧ -1 ≤ d

-- Write the speed of descent of the given scalar profile as W(p).
-- The last inequality makes the graph a barrier for w + m*g(p).
private structure Envelope (A : Model) where
  W : ℝ → ℝ
  pos : ∀ p ∈ Ioo 0 A.P, 0 < W p
  small : ∀ p ∈ Ioo 0 A.P, W p ≤ A.v*p
  large : ∀ p ∈ Ioo 0 A.P, W p ≤ A.P-p
  slope : ∀ p ∈ Ioo 0 A.P, ∃ d, HasDerivAt W d p ∧
    d * W p = A.v * W p - A.g p ∧ 0 ≤ W p + A.g p*d

private lemma Model.g_le (A : Model) {p : ℝ} (hp : p ∈ Icc 0 A.P) :
    A.g p ≤ A.P - p := by
  have aux (z) (hz : z ∈ Icc 0 A.P) :
      ∃ d, HasDerivAt (fun x => A.g x + x) d z ∧ 0 ≤ d := by
    obtain ⟨d, hd, h⟩ := A.dg z hz
    exact ⟨_, hd.add (hasDerivAt_id' z), by linarith⟩
  have mon : MonotoneOn (fun x => A.g x + x) (Icc 0 A.P) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (aux z hz).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun z hz => (aux z (interior_subset hz)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨d, hd, h⟩ := aux z (interior_subset hz)
      rwa [hd.deriv]
  have := mon hp (right_mem_Icc.mpr A.hp.le) hp.2
  dsimp at this
  linarith [A.gP]

private lemma Model.f_nn (A : Model) {p : ℝ} (hp : p ∈ Icc 0 A.P) : 0 ≤ A.f p := by
  rw [A.fg p hp]
  apply mul_nonneg (A.Fpos p hp).le
  rcases hp.1.eq_or_lt with h|h
  · rw [← h, A.g0]
  rcases hp.2.eq_or_lt with h'|h'
  · rw [h', A.gP]
  exact (A.gpos p ⟨h, h'⟩).le

private lemma pastSmall {p w : ℝ → ℝ} {P ε : ℝ} (hp : ∀ t, p t ∈ Ioo 0 P)
    (dp : ∀ t, HasDerivAt p (-w t) t) (b : ℝ) (he : 0 < ε) :
    ∃ a ≤ b, w a < ε := by
  have hP := (hp b).1.trans (hp b).2
  let a := b - (P / ε + 1)
  have hab : a < b := sub_lt_self _ (by positivity)
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope p (fun t => -w t) hab
    (HasDerivAt.continuousOn fun t _ => dp t) (fun t _ => dp t)
  refine ⟨z, hz.2.le, ?_⟩
  have e : ε * (b - a) = P + ε := by unfold a; field_simp; ring
  have hw := (eq_div_iff (sub_pos.mpr hab).ne').mp h
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hab)).mp
  linarith [(hp a).2, (hp b).1]

-- For k > 0 with k*(k+v) = 1, the inequality g' ≥ -1 implies w ≥ k*g.
-- Together with w' = g - v*w this yields W + g*W' ≥ 0 in the p coordinate.
private lemma scalarBounds (A : Model) {p w : ℝ → ℝ} (hp : ∀ t, p t ∈ Ioo 0 A.P)
    (dp : ∀ t, HasDerivAt p (-w t) t)
    (dw : ∀ t, HasDerivAt w (A.g (p t) - A.v * w t) t)
    (tb : Tendsto p atBot (𝓝 A.P)) :
    ∀ t, 0 < w t ∧ w t ≤ A.v*p t ∧ w t ≤ A.P-p t ∧
      0 ≤ w t ^ 2 + A.v * A.g (p t) * w t - A.g (p t) ^ 2 := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  have hv := A.hv
  have wn (b) : 0 ≤ w b := by
    by_contra! h
    obtain ⟨a, ha, hpa⟩ := (eventually_le_atBot b |>.and
      (tb.eventually (lt_mem_nhds (hp b).2))).exists
    have neg (z) (hz : z ∈ Icc a b) : w z ≤ w b := by
      have e := fall (f := fun s => -w s) hz.2 cw.neg.continuousOn
        (fun x _ hx => ⟨_, (dw x).neg, by
          have hx' : w x < 0 := neg_pos.mp hx
          linarith [A.gpos _ (hp x), mul_neg_of_pos_of_neg hv hx']⟩) (neg_pos.mpr h)
      exact neg_le_neg_iff.mp e
    have mm : MonotoneOn p (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) cp.continuousOn
        (fun t _ => (dp t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(dp t).deriv]; linarith [neg t (interior_subset ht)])
    exact hpa.not_ge (mm (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha)
  obtain ⟨k, hk, hke⟩ := intermediate_value_Icc (f := fun x : ℝ => x * (x + A.v))
    (show (0:ℝ) ≤ 1 by norm_num) (by fun_prop) (show (1:ℝ) ∈ Icc (0*(0+A.v)) (1*(1+A.v))
      from ⟨by linarith, by linarith⟩)
  have hk0 : 0 < k := lt_of_le_of_ne hk.1 (by intro e; rw [← e] at hke; norm_num at hke)
  have lo (t) : k*A.g (p t) ≤ w t := by
    let D := fun z => k * A.g (p z) - w z
    have dd (z) : ∃ d, HasDerivAt D d z ∧ d ≤ -(k + A.v) * D z := by
      obtain ⟨d, hd, hd'⟩ := A.dg (p z) (Ioo_subset_Icc_self (hp z))
      refine ⟨_, ((hd.comp z (dp z)).const_mul k).sub (dw z), ?_⟩
      dsimp only [D]
      linarith [mul_nonneg (mul_nonneg hk0.le (show 0 ≤ d + 1 by linarith)) (wn z),
        congrArg (fun x => x * A.g (p z)) hke]
    have cd : Continuous D := continuous_iff_continuousAt.mpr fun z =>
      (dd z).choose_spec.1.continuousAt
    have tg := ((A.dg A.P (right_mem_Icc.mpr A.hp.le)).choose_spec.1.continuousAt.tendsto.comp tb).const_mul k
    rw [A.gP, mul_zero] at tg
    by_contra! h
    have ht : 0 < D t := sub_pos.mpr h
    obtain ⟨a, ha, hh⟩ := (eventually_le_atBot t |>.and (tg.eventually (gt_mem_nhds ht))).exists
    have hf := fall ha cd.continuousOn (fun z _ hz => by
      obtain ⟨d, h1, h2⟩ := dd z
      exact ⟨d, h1, h2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le)⟩) ht
    change k * A.g (p a) < D t at hh
    have : D a ≤ k * A.g (p a) := sub_le_self _ (wn a)
    linarith
  intro t
  have hg := A.gpos _ (hp t)
  refine ⟨(mul_pos hk0 hg).trans_le (lo t), ?_, ?_, ?_⟩
  · let D := fun z => w z - A.v * p z
    have mon : Monotone D := by
      have dD (z) : HasDerivAt D (A.g (p z)) z := by
        have dz := (dw z).sub ((dp z).const_mul A.v)
        rw [mul_neg, sub_neg_eq_add, sub_add_cancel] at dz
        exact dz
      exact monotone_of_deriv_nonneg (fun z => (dD z).differentiableAt)
        (fun z => by rw [(dD z).deriv]; exact (A.gpos _ (hp z)).le)
    by_contra! h
    have ht : 0 < D t := sub_pos.mpr h
    let b := t + (p t / D t + 1)
    have htb : t < b := lt_add_of_pos_right _ (by have := (hp t).1; positivity)
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope p (fun x => -w x) htb cp.continuousOn
      (fun z _ => dp z)
    have he' := (eq_div_iff (sub_pos.mpr htb).ne').mp he
    have e : D t * (b-t) = p t + D t := by unfold b; field_simp; ring
    have hh : D t ≤ w z := (mon hz.1.le).trans (sub_le_self _ (mul_pos hv (hp z).1).le)
    linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr htb.le), (hp b).1]
  · by_contra! h
    let D := fun z => w z - (A.P - p z)
    have ht : 0 < D t := sub_pos.mpr h
    obtain ⟨a, ha, ha'⟩ := pastSmall hp dp t ht
    have cd : Continuous D := by unfold D; fun_prop
    have hh := fall ha cd.continuousOn (fun z _ hz => by
      refine ⟨_, (dw z).sub ((dp z).const_sub A.P), ?_⟩
      dsimp [D] at hz
      linarith [A.g_le (Ioo_subset_Icc_self (hp z)), mul_nonneg hv.le (wn z)]) ht
    have : D a ≤ w a := sub_le_self _ (sub_nonneg.mpr (hp a).2.le)
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr (lo t))
      (add_nonneg (wn t) (mul_nonneg (add_pos hk0 hv).le hg.le))
    linarith [congrArg (fun x => x * A.g (p t)^2) hke]

private theorem makeEnvelope (A : Model) {p w : ℝ → ℝ} (hp : ∀ t, p t ∈ Ioo 0 A.P)
    (dp : ∀ t, HasDerivAt p (-w t) t)
    (dw : ∀ t, HasDerivAt w (A.g (p t) - A.v * w t) t)
    (tb : Tendsto p atBot (𝓝 A.P)) (tt : Tendsto p atTop (𝓝 0)) :
    Nonempty (Envelope A) := by
  have bounds := scalarBounds A hp dp dw tb
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have dec : StrictAnti p := strictAnti_of_deriv_neg fun z => by
    rw [(dp z).deriv]
    exact neg_neg_of_pos (bounds z).1
  let T := Function.invFun p
  have inv (x) (hx : x ∈ Ioo 0 A.P) : p (T x) = x := by
    obtain ⟨b, hb⟩ := (tt.eventually (gt_mem_nhds hx.1)).exists
    obtain ⟨a, ha⟩ := (tb.eventually (lt_mem_nhds hx.2)).exists
    exact Function.invFun_eq (intermediate_value_univ b a cp ⟨hb.le, ha.le⟩)
  let W := w ∘ T
  have B (x) (hx : x ∈ Ioo 0 A.P) : 0 < W x ∧ W x ≤ A.v*x ∧ W x ≤ A.P-x ∧
      0 ≤ W x ^ 2 + A.v * A.g x * W x - A.g x ^ 2 := by
    have h := bounds (T x)
    rw [inv x hx] at h
    exact h
  refine ⟨W, fun x hx => (B x hx).1, fun x hx => (B x hx).2.1, fun x hx => (B x hx).2.2.1, ?_⟩
  intro x hx
  have ev : ∀ᶠ y in 𝓝 x, p (T y) = y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact inv y hy
  have ct : ContinuousAt T x := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have h : x < p a := (inv x hx) ▸ dec ha
      filter_upwards [ev, gt_mem_nhds h] with y ey hy
      exact lt_of_not_ge fun hh => (show p (T y) < p a by rwa [ey]).not_ge (dec.antitone hh)
    · intro a ha
      have h : p a < x := (inv x hx) ▸ dec ha
      filter_upwards [ev, lt_mem_nhds h] with y ey hy
      exact lt_of_not_ge fun hh => (show p a < p (T y) by rwa [ey]).not_ge (dec.antitone hh)
  have hw : 0 < w (T x) := (B x hx).1
  have dt := HasDerivAt.of_local_left_inverse ct (dp (T x)) (neg_ne_zero.mpr hw.ne') ev
  have dh := (dw (T x)).comp x dt
  rw [inv x hx] at dh
  refine ⟨_, dh, ?_, ?_⟩
  · unfold W
    simp only [Function.comp_apply]
    field_simp
    ring
  · have h := (B x hx).2.2.2
    unfold W at *
    simp only [Function.comp_apply] at h ⊢
    rw [inv_neg]
    field_simp
    linarith

private def Model.cap (A : Model) : State := ![A.P, 2, 1, 1]

private def Model.R (A : Model) (n : ℝ) := A.r * (1 - n) + 1

private def Model.V (A : Model) (x : State) : State :=
  ![-x 1, A.R (x 2) * A.f (x 0) - (A.v + 2 * x 3) * x 1, x 2 * x 3,
    1 - A.R (x 2) * A.F (x 0) - A.v * x 3 - (x 3)^2]

private def Model.field (A : Model) (x : State) : State :=
  A.V (fun i => cut (A.cap i) (x i))

private lemma Model.flow (A : Model) : Nonempty (Flow A.field) := by
  apply cut_flow
  · intro i
    fin_cases i <;> norm_num [Model.cap, A.hp.le]
  · have : ContDiff ℝ 1 A.f := A.cf
    have : ContDiff ℝ 1 A.F := A.cF
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [Model.V, Model.R] <;> fun_prop

private lemma Model.Rpos (A : Model) {n : ℝ} (hn : n ≤ 1) : 0 < A.R n := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg A.hr.le (sub_nonneg.mpr hn)) one_pos

private structure Safe (A : Model) (x : State) : Prop where
  hp : x 0 ∈ Icc 0 A.P
  hw : x 1 ∈ Icc 0 2
  hn : x 2 ∈ Icc 0 1
  hm : x 3 ∈ Icc 0 1
  low : x 1 ≤ A.v * x 0
  high : x 1 ≤ A.P - x 0

variable {A : Model}

private lemma Safe.mem {x : State} (h : Safe A x) : x ∈ Icc 0 A.cap := by
  constructor <;> intro i <;> fin_cases i
  · exact h.hp.1
  · exact h.hw.1
  · exact h.hn.1
  · exact h.hm.1
  · exact h.hp.2
  · exact h.hw.2
  · exact h.hn.2
  · exact h.hm.2

private lemma Safe.lim {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → State} {x : State}
    (hu : Tendsto u l (𝓝 x)) (hs : ∀ᶠ i in l, Safe A (u i)) : Safe A x := by
  have t := tendsto_pi_nhds.mp hu
  exact ⟨isClosed_Icc.mem_of_tendsto (t 0) (hs.mono fun _ h => h.hp),
    isClosed_Icc.mem_of_tendsto (t 1) (hs.mono fun _ h => h.hw),
    isClosed_Icc.mem_of_tendsto (t 2) (hs.mono fun _ h => h.hn),
    isClosed_Icc.mem_of_tendsto (t 3) (hs.mono fun _ h => h.hm),
    le_of_tendsto_of_tendsto (t 1) ((t 0).const_mul A.v) (hs.mono fun _ h => h.low),
    le_of_tendsto_of_tendsto (t 1) ((t 0).const_sub A.P) (hs.mono fun _ h => h.high)⟩

private lemma Safe.field_eq {x : State} (h : Safe A x) : A.field x = A.V x := by
  have he : (fun i => cut (A.cap i) (x i)) = x := funext fun i =>
    cut_eq ⟨h.mem.1 i, h.mem.2 i⟩
  rw [Model.field, he]

private abbrev PathOf (A : Model) (u : ℝ → State) :=
  ∀ t, HasDerivAt u (A.field (u t)) t

private lemma pathComp {u : ℝ → State} (du : PathOf A u) (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun z => u z i) (A.field (u t) i) t :=
  hasDerivAt_pi.mp (du t) i

private lemma pathCont {u : ℝ → State} (du : PathOf A u) (i : Fin 4) :
    Continuous (fun z => u z i) :=
  continuous_iff_continuousAt.mpr fun t => (pathComp du t i).continuousAt

private lemma pathMono {u : ℝ → State} (du : PathOf A u) :
    Antitone (fun z => u z 0) ∧ Monotone (fun z => u z 2) := by
  constructor
  · apply antitone_of_deriv_nonpos (fun t => (pathComp du t 0).differentiableAt)
    intro t
    rw [(pathComp du t 0).deriv]
    exact neg_nonpos.mpr (cut_mem (show (0:ℝ) ≤ 2 by norm_num) (u t 1)).1
  · apply monotone_of_deriv_nonneg (fun t => (pathComp du t 2).differentiableAt)
    intro t
    rw [(pathComp du t 2).deriv]
    exact mul_nonneg (cut_mem zero_le_one (u t 2)).1 (cut_mem zero_le_one (u t 3)).1

private lemma pathSigns {u : ℝ → State} (du : PathOf A u)
    (hw : u 0 1 = 0) (hm : u 0 3 = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ u t 1 ∧ u t 3 ≤ 1 := by
  constructor
  · apply neg_nonpos.mp
    apply barrier (f := fun z => -u z 1) ht (pathCont du 1).neg.continuousOn (by simp [hw])
    intro z _ hz
    refine ⟨_, (pathComp du z 1).neg, neg_nonpos.mpr ?_⟩
    have hc : cut 2 (u z 1) = 0 := by simp [cut, max_eq_right (neg_pos.mp hz).le]
    change 0 ≤ A.R (cut 1 (u z 2))*A.f (cut A.P (u z 0)) -
      (A.v + 2 * cut 1 (u z 3)) * cut 2 (u z 1)
    rw [hc, mul_zero, sub_zero]
    exact mul_nonneg (A.Rpos (cut_mem zero_le_one _).2).le (A.f_nn (cut_mem A.hp.le _))
  · apply sub_nonpos.mp
    apply barrier (f := fun z => u z 3 - 1) ht ((pathCont du 3).sub continuous_const).continuousOn
      (by simp [hm])
    intro z _ hz
    refine ⟨_, (pathComp du z 3).sub_const 1, ?_⟩
    have hc : cut 1 (u z 3) = 1 :=
      min_eq_right ((sub_pos.mp hz).le.trans (le_max_left _ _))
    change 1 - A.R (cut 1 (u z 2))*A.F (cut A.P (u z 0)) -
      A.v * cut 1 (u z 3) - cut 1 (u z 3)^2 ≤ 0
    rw [hc]
    linarith [A.hv, mul_pos (A.Rpos (cut_mem zero_le_one (u z 2)).2)
      (A.Fpos _ (cut_mem A.hp.le (u z 0)))]

-- The correction m*g cancels the factor R*F between the two equations.
private lemma correctedSlope {v R F g j m w W d : ℝ}
    (hg : 0 < g) (hj : -1 ≤ j) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hW : 0 < W) (he : d*W = v*W - g) (hl : 0 ≤ W + g*d)
    (hc : W ≤ w + m*g) :
    R*(F*g) - (v+2*m)*w + ((1-R*F-v*m-m^2)*g + m*(j*(-w))) - d*(-w) ≤ 0 := by
  have hd : 0 < v - d := pos_of_mul_pos_left (b := W) (by linarith) hW.le
  have h1 := mul_nonneg (add_pos_of_pos_of_nonneg hd hm).le (sub_nonneg.mpr hc)
  have h2 := mul_nonneg hm hl
  have h3 := mul_nonneg (mul_nonneg hm hw) (show 0 ≤ j + 1 by linarith)
  linarith

private lemma upperBarrier (B : Envelope A) {u : ℝ → State} (du : PathOf A u)
    (hp : u 0 0 < A.P) (hw : u 0 1 = 0) (hm : u 0 3 = 0)
    (hn : ∀ t, 0 ≤ t → u t 2 ∈ Icc 0 1) (hM : ∀ t, 0 ≤ t → 0 ≤ u t 3)
    {b : ℝ} (hb : 0 ≤ b) (hpb : 0 < u b 0) :
    u b 1 ≤ A.v * u b 0 ∧ u b 1 ≤ A.P - u b 0 := by
  let D := fun t => u t 1 + u t 3 * A.g (u t 0) - B.W (u t 0)
  have ip (z) (hz : z ∈ Icc 0 b) : u z 0 ∈ Ioo 0 A.P :=
    ⟨hpb.trans_le ((pathMono du).1 hz.2), ((pathMono du).1 hz.1).trans_lt hp⟩
  have aux (z) (hz : z ∈ Icc 0 b) : ∃ d, HasDerivAt D d z ∧ (0 < D z → d ≤ 0) := by
    have hpz := ip z hz
    obtain ⟨j, hj, hj'⟩ := A.dg (u z 0) (Ioo_subset_Icc_self hpz)
    obtain ⟨d, hd, de, dl⟩ := B.slope (u z 0) hpz
    have hmz : u z 3 ∈ Icc 0 1 := ⟨hM z hz.1, (pathSigns du hw hm hz.1).2⟩
    have d0 : HasDerivAt (fun x => u x 0) (-cut 2 (u z 1)) z := pathComp du z 0
    have d1 : HasDerivAt (fun x => u x 1)
        (A.R (cut 1 (u z 2)) * A.f (cut A.P (u z 0)) -
          (A.v + 2 * cut 1 (u z 3)) * cut 2 (u z 1)) z := pathComp du z 1
    have d3 : HasDerivAt (fun x => u x 3)
        (1 - A.R (cut 1 (u z 2)) * A.F (cut A.P (u z 0)) -
          A.v * cut 1 (u z 3) - cut 1 (u z 3)^2) z := pathComp du z 3
    rw [cut_eq (Ioo_subset_Icc_self hpz), cut_eq hmz, cut_eq (hn z hz.1)] at d1 d3
    rw [A.fg _ (Ioo_subset_Icc_self hpz)] at d1
    refine ⟨_, (d1.add (d3.mul (hj.comp z d0))).sub (hd.comp z d0), fun h => ?_⟩
    exact correctedSlope (A.gpos _ hpz) hj' hmz.1 (cut_mem (by norm_num) _).1
      (B.pos _ hpz) de dl (by
        rw [cut, ← sub_le_iff_le_add]
        apply le_min
        · exact (sub_le_iff_le_add.mpr (sub_pos.mp h).le).trans (le_max_left _ _)
        · have h1 := B.large _ hpz
          linarith [mul_nonneg hmz.1 (A.gpos _ hpz).le, A.hP, hpz.1])
  have h0 : D 0 ≤ 0 := by
    dsimp only [D]
    rw [hw, hm, zero_mul, zero_add]
    exact sub_nonpos.mpr (B.pos _ (ip 0 (left_mem_Icc.mpr hb))).le
  have hDb := barrier hb (f := D)
    (fun z hz => (aux z hz).choose_spec.1.continuousAt.continuousWithinAt)
    h0 (fun z hz h => by
      obtain ⟨d, hd, hd'⟩ := aux z (Ioo_subset_Icc_self hz)
      exact ⟨d, hd, hd' h⟩)
  have hbp := ip b (right_mem_Icc.mpr hb)
  have h : u b 1 ≤ B.W (u b 0) := (le_add_of_nonneg_right
    (mul_nonneg (hM b hb) (A.gpos _ hbp).le)).trans (sub_nonpos.mp hDb)
  exact ⟨h.trans (B.small _ hbp), h.trans (B.large _ hbp)⟩

private lemma safeRay (B : Envelope A) {u : ℝ → State} (du : PathOf A u)
    (hp : u 0 0 ∈ Ioo 0 A.P) (hw : u 0 1 = 0) (hm : u 0 3 = 0)
    (hn : ∀ t, 0 ≤ t → u t 2 ∈ Icc 0 1) (hM : ∀ t, 0 ≤ t → 0 ≤ u t 3) :
    ∀ b, 0 ≤ b → Safe A (u b) := by
  intro b hb
  have bound := fun {z} (hz : 0 ≤ z) (hpz : 0 < u z 0) =>
    upperBarrier B du hp.2 hw hm hn hM hz hpz
  have pos : 0 < u b 0 := by
    by_contra! h
    obtain ⟨z, hz, _, he, hy⟩ := firstZero (pathCont du 0) hb hp.1 h
    have e := expBound (u := fun y => -u y 0) (k := -A.v) hz.le (pathCont du 0).neg
      (fun y hy' => by
        refine ⟨_, (pathComp du y 0).neg, ?_⟩
        change - - cut 2 (u y 1) ≤ -A.v * -u y 0
        rw [neg_neg, neg_mul_neg, cut, max_eq_left (pathSigns du hw hm hy'.1.le).1]
        exact (min_le_left _ _).trans (bound hy'.1.le (hy y ⟨hy'.1.le, hy'.2⟩)).1)
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hp.1) (Real.exp_pos _)).not_ge
      ((mul_nonneg (neg_nonneg.mpr he) (Real.exp_pos _).le).trans e)
  have h := bound hb pos
  exact ⟨⟨pos.le, ((pathMono du).1 hb).trans hp.2.le⟩,
    ⟨(pathSigns du hw hm hb).1, by linarith [h.2, A.hP]⟩, hn b hb,
    ⟨hM b hb, (pathSigns du hw hm hb).2⟩, h.1, h.2⟩

private lemma flatSegment {u : ℝ → State} (du : PathOf A u) {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ x ∈ Ioo a b, u x 3 ≤ 0) : u b 2 = u a 2 := by
  apply le_antisymm _ ((pathMono du).2 hab)
  have ha : AntitoneOn (fun x => u x 2) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (pathCont du 2).continuousOn
      (fun t _ => (pathComp du t 2).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(pathComp du t 2).deriv]
    change cut 1 (u t 2) * cut 1 (u t 3) ≤ 0
    simp only [cut, max_eq_right (hm t ht), min_eq_left zero_le_one, mul_zero, le_refl]
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma cut_mono {a b : ℝ} (c : ℝ) (h : a ≤ b) : cut c a ≤ cut c b :=
  min_le_min (max_le_max h le_rfl) le_rfl

private lemma mnegDeriv {u : ℝ → State} (du : PathOf A u) {z : ℝ} (hz : u z 3 ≤ 0) :
    HasDerivAt (fun t => u t 3)
      (1 - A.R (cut 1 (u z 2)) * A.F (cut A.P (u z 0))) z := by
  have h : HasDerivAt (fun t => u t 3)
      (1 - A.R (cut 1 (u z 2)) * A.F (cut A.P (u z 0)) -
        A.v * cut 1 (u z 3) - cut 1 (u z 3)^2) z := pathComp du z 3
  have hc : cut 1 (u z 3) = 0 := by simp [cut, max_eq_right hz]
  simpa only [hc, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] using h

-- After m crosses below zero the clipped density stays constant and m cannot return.
private lemma disjointExits {u : ℝ → State} (du : PathOf A u) (hm : u 0 3 = 0)
    {t : ℝ} (ht : 0 ≤ t) (hn : u t 3 < 0) (s : ℝ) : u s 2 ≤ 1 := by
  have bad : ∃ z ∈ Ioo 0 t, u z 3 < 0 ∧
      1 - A.R (cut 1 (u z 2)) * A.F (cut A.P (u z 0)) < 0 := by
    by_contra! h
    have := barrier (f := fun z => -u z 3) ht (pathCont du 3).neg.continuousOn (by simp [hm])
      (fun z hz h' => ⟨_, (mnegDeriv du (neg_pos.mp h').le).neg,
        neg_nonpos.mpr (h z hz (neg_pos.mp h'))⟩)
    linarith
  obtain ⟨z, _, hz, he⟩ := bad
  have hzn : u z 2 ≤ 1 := by
    by_contra! h
    have hc : cut 1 (u z 2) = 1 := min_eq_right (h.le.trans (le_max_left _ _))
    rw [hc, Model.R, sub_self, mul_zero, zero_add, one_mul] at he
    have hf := A.Fdec (left_mem_Icc.mpr A.hp.le) (cut_mem A.hp.le (u z 0))
      (cut_mem A.hp.le (u z 0)).1
    linarith [A.F0]
  rcases le_total s z with h|h
  · exact ((pathMono du).2 h).trans hzn
  suffices hm' : ∀ x ∈ Ioo z s, u x 3 ≤ 0 by
    rw [flatSegment du h hm']
    exact hzn
  intro x hx
  by_contra! hc
  obtain ⟨b, hzb, _, hb, hi⟩ := firstZero (pathCont du 3).neg hx.1.le
    (neg_pos.mpr hz) (neg_nonpos.mpr hc.le)
  have ha : AntitoneOn (fun y => u y 3) (Icc z b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (pathCont du 3).continuousOn
      (fun y _ => (pathComp du y 3).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro y hy
    rw [(mnegDeriv du (neg_pos.mp (hi y ⟨hy.1.le, hy.2⟩)).le).deriv]
    rw [flatSegment du hy.1.le (fun a ha =>
      (neg_pos.mp (hi a ⟨ha.1.le, ha.2.trans hy.2⟩)).le)]
    have hf := A.Fdec (cut_mem A.hp.le (u y 0)) (cut_mem A.hp.le (u z 0))
      (cut_mono _ ((pathMono du).1 hy.1.le))
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hf
      (A.Rpos (cut_mem zero_le_one _).2).le) 1).trans he.le
  have hmb := ha (left_mem_Icc.mpr hzb.le) (right_mem_Icc.mpr hzb.le) hzb.le
  dsimp at hmb hb
  linarith

private lemma zeroStart {u : ℝ → State} (du : PathOf A u) (hn : u 0 2 = 0)
    {t : ℝ} (ht : 0 ≤ t) : u t 2 ≤ 1 := by
  have h := expBound (k := 1) ht (pathCont du 2) (fun z hz => by
    refine ⟨_, pathComp du z 2, ?_⟩
    change cut 1 (u z 2) * cut 1 (u z 3) ≤ 1 * u z 2
    have h0 : 0 ≤ u z 2 := hn ▸ (pathMono du).2 hz.1.le
    rw [one_mul]
    exact (mul_le_of_le_one_right (cut_mem zero_le_one _).1
      (cut_mem zero_le_one _).2).trans ((min_le_left _ _).trans_eq (max_eq_left h0)))
  rw [hn, zero_mul] at h
  exact (nonpos_of_mul_nonpos_left h (Real.exp_pos _)).trans zero_le_one

private lemma rise {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) (h : 0 < d) :
    ∃ y > x, f x < f y := by
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, he⟩ := (ev.and
    (hd.tendsto_slope_zero_right.eventually (lt_mem_nhds h))).exists
  have ht' : 0 < t := ht
  exact ⟨x+t, lt_add_of_pos_right _ ht', sub_pos.mp (pos_of_mul_pos_right
    (show 0 < t⁻¹ * (f (x+t) - f x) from he) (inv_pos.mpr ht').le)⟩

private lemma oneStart {u : ℝ → State} (du : PathOf A u) (hn : u 0 2 = 1)
    (hm : u 0 3 = 0) (hp : u 0 0 ∈ Ioo 0 A.P) :
    ∃ t ≥ 0, 1 < u t 2 := by
  have hd := mnegDeriv du hm.le
  rw [hn, cut_eq (right_mem_Icc.mpr zero_le_one), cut_eq (Ioo_subset_Icc_self hp),
    Model.R, sub_self, mul_zero, zero_add, one_mul] at hd
  obtain ⟨s, hs, hms⟩ := rise hd (sub_pos.mpr (A.Flt _ ⟨hp.1, hp.2.le⟩))
  have hns : 1 ≤ u s 2 := hn ▸ (pathMono du).2 hs.le
  have hd' : 0 < A.field (u s) 2 := by
    change 0 < cut 1 (u s 2) * cut 1 (u s 3)
    have hs' : 0 < u s 3 := hm ▸ hms
    exact mul_pos (lt_min (lt_max_of_lt_left (zero_lt_one.trans_le hns)) one_pos)
      (lt_min (lt_max_of_lt_left hs') one_pos)
  obtain ⟨t, ht, h⟩ := rise (pathComp du s 2) hd'
  exact ⟨t, (hs.trans ht).le, hns.trans_lt h⟩

-- Vary n at time zero with both velocities zero. The two open exit sets
-- m < 0 somewhere and n > 1 somewhere cannot cover the initial interval.
private theorem shoot (B : Envelope A) (S : Flow A.field) {p : ℝ} (hp : p ∈ Ioo 0 A.P) :
    ∃ x, x 0 = p ∧ ∀ t, 0 ≤ t → Safe A (S.run x t) := by
  let x : ℝ → State := fun n => ![p, 0, n, 0]
  let u := fun n => S.run (x n)
  have du (n) : PathOf A (u n) := S.vel (x n)
  have hu (n) : u n 0 = x n := S.init _
  have cu (t : ℝ) (i : Fin 4) : Continuous (fun n => u n t i) := by
    have cx : Continuous x := by
      apply continuous_pi
      intro j
      fin_cases j <;> simp [x] <;> fun_prop
    exact (continuous_apply i).comp ((S.dep t).comp cx)
  let U := {n | ∃ t ≥ 0, u n t 3 < 0}
  let V := {n | ∃ t ≥ 0, 1 < u n t 2}
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro n ⟨t, ht, h⟩
    filter_upwards [(cu t 3).continuousAt.eventually (gt_mem_nhds h)] with m hm
    exact ⟨t, ht, hm⟩
  have ov : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro n ⟨t, ht, h⟩
    filter_upwards [(cu t 2).continuousAt.eventually (lt_mem_nhds h)] with m hm
    exact ⟨t, ht, hm⟩
  have ex : ∃ n ∈ Icc (0:ℝ) 1, n ∉ U ∪ V := by
    by_contra! h
    have hu0 : 0 ∈ U := (h 0 (left_mem_Icc.mpr zero_le_one)).resolve_right (by
      rintro ⟨t, ht, h⟩
      exact h.not_ge (zeroStart (du 0) (by rw [hu]; rfl) ht))
    have hv1 : 1 ∈ V := oneStart (du 1) (by rw [hu]; rfl) (by rw [hu]; rfl) (by rw [hu]; exact hp)
    obtain ⟨n, _, ⟨t, ht, h1⟩, ⟨s, _, h2⟩⟩ := isPreconnected_Icc U V ou ov
      (fun n hn => h n hn) ⟨0, left_mem_Icc.mpr zero_le_one, hu0⟩
      ⟨1, right_mem_Icc.mpr zero_le_one, hv1⟩
    exact h2.not_ge (disjointExits (du n) (by rw [hu]; rfl) ht h1 s)
  obtain ⟨n, hn, good⟩ := ex
  refine ⟨x n, rfl, safeRay (u := u n) B (du n) (by rw [hu]; exact hp) (by rw [hu]; rfl)
    (by rw [hu]; rfl) ?_ ?_⟩
  · intro t ht
    refine ⟨le_trans ?_ ((pathMono (du n)).2 ht), le_of_not_gt fun h => good (.inr ⟨t, ht, h⟩)⟩
    change 0 ≤ u n 0 2
    rw [hu]
    exact hn.1
  · exact fun t ht => le_of_not_gt fun h => good (.inl ⟨t, ht, h⟩)

private lemma safeDeriv {u : ℝ → State} (du : PathOf A u) {t : ℝ} (h : Safe A (u t))
    (i : Fin 4) : HasDerivAt (fun z => u z i) (A.V (u t) i) t := by
  rw [← h.field_eq]
  exact pathComp du t i

private def Model.N (A : Model) (p : ℝ) :=
  max 0 (1 - (1 - A.F p) / (A.r * A.F p))

private lemma Model.N0 (A : Model) : A.N 0 = 1 := by
  simp [Model.N, A.F0]

private lemma stationaryValues {u : ℝ → State} (du : PathOf A u) {p n : ℝ}
    (h : ∀ t, Safe A (u t) ∧ u t 0 = p ∧ u t 2 = n) :
    (p = 0 ∨ p = A.P) ∧ n = A.N p := by
  have d t := safeDeriv du (h t).1
  have zero (i : Fin 4) {x : ℝ} (hx : ∀ t, u t i = x) (z) : A.V (u z) i = 0 := by
    have dz := d z i
    rw [show (fun t => u t i) = fun _ => x from funext hx] at dz
    exact dz.unique (hasDerivAt_const z x)
  have hp t := (h t).2.1
  have hn t := (h t).2.2
  have ip : p ∈ Icc 0 A.P := hp 0 ▸ (h 0).1.hp
  have in' : n ∈ Icc 0 1 := hn 0 ▸ (h 0).1.hn
  have hw (t) : u t 1 = 0 := neg_eq_zero.mp (show -(u t 1) = 0 from zero 0 hp t)
  have hr := A.Rpos in'.2
  have hf := A.Fpos p ip
  constructor
  · have e : A.R (u 0 2) * A.f (u 0 0) - (A.v + 2 * u 0 3) * u 0 1 = 0 := zero 1 hw 0
    rw [hn, hp, hw, mul_zero, sub_zero, A.fg _ ip] at e
    by_contra! h'
    exact (mul_pos hr (mul_pos hf (A.gpos p
      ⟨lt_of_le_of_ne ip.1 (Ne.symm h'.1), lt_of_le_of_ne ip.2 h'.2⟩))).ne' e
  · have dm (t) : HasDerivAt (fun z => u z 3)
        (1 - A.R n * A.F p - A.v * u t 3 - (u t 3)^2) t := by
      rw [← hn t, ← hp t]
      exact d t 3
    have hq : A.R n * A.F p ≤ 1 := by
      by_contra! hq'
      obtain ⟨z, _, hz⟩ := neg_of_deriv_le_ray (fun t => u t 3)
        (fun t => (dm t).differentiableAt) 0 (A.R n * A.F p - 1) (by linarith) (by
          intro t _
          rw [(dm t).deriv]
          linarith [mul_nonneg A.hv.le (h t).1.hm.1, sq_nonneg (u t 3)])
      exact hz.not_ge (h z).1.hm.1
    have hm : 0 < n → A.R n * A.F p = 1 := by
      intro hpos
      have mh (t) : u t 3 = 0 := by
        have h' : u t 2 * u t 3 = 0 := zero 2 hn t
        rw [hn] at h'
        exact (mul_eq_zero.mp h').resolve_left hpos.ne'
      have h' : 1 - A.R (u 0 2) * A.F (u 0 0) - A.v * u 0 3 - (u 0 3)^2 = 0 := zero 3 mh 0
      rw [hn, hp, mh] at h'
      linarith
    have den := mul_pos A.hr hf
    unfold Model.N
    apply le_antisymm
    · rcases in'.1.eq_or_lt with h0 | h0
      · exact h0.ge.trans (le_max_left _ _)
      apply le_trans _ (le_max_right _ _)
      rw [le_sub_comm, div_le_iff₀ den]
      have hh := hm h0
      unfold Model.R at hh
      linarith
    · apply max_le in'.1
      rw [sub_le_comm, le_div_iff₀ den]
      unfold Model.R at hq
      linarith

-- A limit of translated states lies on a trajectory with constant p and n.
-- This avoids assuming that the derivatives have limits at infinity.
private lemma limitingValues (S : Flow A.field) (x : State) (τ : ℕ → ℝ) (p n : ℝ)
    (h : ∀ s : ℝ, (∀ᶠ j in atTop, Safe A (S.run x (s + τ j))) ∧
      Tendsto (fun j => S.run x (s + τ j) 0) atTop (𝓝 p) ∧
      Tendsto (fun j => S.run x (s + τ j) 2) atTop (𝓝 n)) :
    (p = 0 ∨ p = A.P) ∧ n = A.N p := by
  have hb : ∀ᶠ j in atTop, S.run x (τ j) ∈ Icc 0 A.cap := by
    filter_upwards [(h 0).1] with j hj
    rw [zero_add] at hj
    exact hj.mem
  obtain ⟨y, _, φ, hφ, hy⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  refine stationaryValues (u := S.run y) (S.vel y) (fun s => ?_)
  have ht : Tendsto (fun j => S.run x (s + τ (φ j))) atTop (𝓝 (S.run y s)) := by
    simp_rw [← S.shift]
    exact ((S.dep s).tendsto y).comp hy
  exact ⟨Safe.lim ht (hφ.tendsto_atTop.eventually (h s).1),
    tendsto_nhds_unique (tendsto_pi_nhds.mp ht 0) ((h s).2.1.comp hφ.tendsto_atTop),
    tendsto_nhds_unique (tendsto_pi_nhds.mp ht 2) ((h s).2.2.comp hφ.tendsto_atTop)⟩

private lemma forwardEnd (S : Flow A.field) (x : State) (hx : x 0 < A.P)
    (h : ∀ t, 0 ≤ t → Safe A (S.run x t)) :
    Tendsto (fun t => S.run x t 0) atTop (𝓝 0) ∧
      Tendsto (fun t => S.run x t 2) atTop (𝓝 1) := by
  let u := S.run x
  have du : PathOf A u := S.vel x
  obtain ⟨mp, mn⟩ := pathMono du
  have hp := tendsto_atTop_ciInf mp (show BddBelow (range (fun t => u t 0)) from by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (h (max t 0) (le_max_right _ _)).hp.1.trans (mp (le_max_left _ _)))
  have hn := tendsto_atTop_ciSup mn (show BddAbove (range (fun t => u t 2)) from by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (mn (le_max_left t 0)).trans (h _ (le_max_right _ _)).hn.2)
  obtain ⟨he, he'⟩ := limitingValues S x (fun j => j)
    (⨅ t, u t 0) (⨆ t, u t 2) (fun s => by
      have ht : Tendsto (fun j : ℕ => s + (j:ℝ)) atTop atTop := by
        apply Filter.tendsto_atTop.mpr
        intro b
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-s))]
          with i hi
        linarith
      exact ⟨(ht.eventually (eventually_ge_atTop 0)).mono fun j hj => h _ hj,
        hp.comp ht, hn.comp ht⟩)
  have hle : (⨅ t, u t 0) ≤ x 0 := le_of_tendsto hp (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (mp ht).trans_eq (congrFun (S.init x) 0))
  have ep := he.resolve_right ((hle.trans_lt hx).ne)
  rw [ep, A.N0] at he'
  rw [ep] at hp
  rw [he'] at hn
  exact ⟨hp, hn⟩

private lemma backwardEnd (S : Flow A.field) (x : State) (hx : 0 < x 0)
    (h : ∀ t, Safe A (S.run x t)) :
    Tendsto (fun t => S.run x t 0) atBot (𝓝 A.P) ∧
      Tendsto (fun t => S.run x t 2) atBot (𝓝 (A.N A.P)) := by
  let u := S.run x
  have du : PathOf A u := S.vel x
  obtain ⟨mp, mn⟩ := pathMono du
  have hp := tendsto_atBot_ciSup mp (show BddAbove (range (fun t => u t 0)) from by
    refine ⟨A.P, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (h t).hp.2)
  have hn := tendsto_atBot_ciInf mn (show BddBelow (range (fun t => u t 2)) from by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (h t).hn.1)
  obtain ⟨he, he'⟩ := limitingValues S x (fun j => -(j:ℝ))
    (⨆ t, u t 0) (⨅ t, u t 2) (fun s => by
      have ht : Tendsto (fun j : ℕ => s + -(j:ℝ)) atTop atBot := by
        apply Filter.tendsto_atBot.mpr
        intro b
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (s-b))]
          with i hi
        linarith
      exact ⟨Eventually.of_forall fun j => h _, hp.comp ht, hn.comp ht⟩)
  have hle : x 0 ≤ (⨆ t, u t 0) := ge_of_tendsto hp (by
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    exact (congrFun (S.init x) 0).symm.le.trans (mp ht))
  have ep := he.resolve_left (hx.trans_le hle).ne'
  rw [ep] at he'
  rw [ep] at hp
  rw [he'] at hn
  exact ⟨hp, hn⟩

private lemma gapBound {u : ℝ → State} (du : PathOf A u) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ Ioo a b, Safe A (u z)) :
    (A.P - u b 0) * Real.exp (-1 * b) ≤ (A.P - u a 0) * Real.exp (-1 * a) := by
  apply expBound (k := 1) hab (continuous_const.sub (pathCont du 0))
  intro z hz
  have dz : HasDerivAt (fun t => u t 0) (-u z 1) z := safeDeriv du (h z hz) 0
  exact ⟨_, dz.const_sub A.P, by rw [neg_neg, one_mul]; exact (h z hz).high⟩

-- Start close enough to P that the crossing of P/2 takes at least time T.
-- Putting that crossing at zero gives a solution on [-T, ∞).
private lemma centeredSegment (B : Envelope A) (S : Flow A.field) (T : ℝ) (hT : 0 ≤ T) :
    ∃ y, y 0 = A.P / 2 ∧ ∀ s, -T ≤ s → Safe A (S.run y s) := by
  let p := A.P - A.P / 4 * Real.exp (-T)
  have hP := A.hp
  have he := Real.exp_pos (-T)
  have hsmall : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)
  have hp : p ∈ Ioo 0 A.P := by
    unfold p
    constructor <;> nlinarith
  obtain ⟨x, hx, hs⟩ := shoot B S hp
  have du : PathOf A (S.run x) := S.vel x
  have mid : A.P / 2 < S.run x T 0 := by
    have h := gapBound du hT (fun z hz => hs z hz.1.le)
    rw [S.init, hx, mul_zero, Real.exp_zero, mul_one, neg_one_mul] at h
    unfold p at h
    apply (mul_lt_mul_iff_left₀ he).mp
    linarith [mul_pos hP he]
  have tt := (forwardEnd S x (hx.trans_lt hp.2) hs).1
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop T).and
    (tt.eventually (gt_mem_nhds (half_pos hP)))).exists
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hb (pathCont du 0).continuousOn
    (show A.P / 2 ∈ Icc (S.run x b 0) (S.run x T 0) from ⟨hb'.le, mid.le⟩)
  refine ⟨S.run x t, ht', fun s h => ?_⟩
  rw [S.shift]
  exact hs _ (by linarith [ht.1])

private lemma wholeLine (B : Envelope A) (S : Flow A.field) :
    ∃ x, x 0 = A.P / 2 ∧ ∀ t, Safe A (S.run x t) := by
  choose y hy hs using fun j : ℕ => centeredSegment B S j (Nat.cast_nonneg j)
  have hbox (j) : y j ∈ Icc 0 A.cap := by
    have h := hs j 0 (neg_nonpos.mpr (Nat.cast_nonneg j))
    rw [S.init] at h
    exact h.mem
  obtain ⟨x, _, φ, hφ, lim⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨x, tendsto_nhds_unique (tendsto_pi_nhds.mp lim 0) ?_, fun t => ?_⟩
  · simpa only [Function.comp_apply, hy] using
      (show Tendsto (fun _ : ℕ => A.P / 2) atTop (𝓝 (A.P / 2)) from tendsto_const_nhds)
  · apply Safe.lim (((S.dep t).tendsto x).comp lim)
    have ht : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (-t))] with j hj
    exact hs (φ j) t (neg_le.mp hj)

private lemma interiorPath {u : ℝ → State} (du : PathOf A u) (h : ∀ t, Safe A (u t))
    (hx : u 0 0 ∈ Ioo 0 A.P) (tn : Tendsto (fun z => u z 2) atTop (𝓝 1)) (t : ℝ) :
    u t 0 ∈ Ioo 0 A.P ∧ 0 < u t 2 := by
  have dp (z) : HasDerivAt (fun y => u y 0) (-u z 1) z := safeDeriv du (h z) 0
  constructor
  · rcases le_total 0 t with ht|ht
    · refine ⟨?_, ((pathMono du).1 ht).trans_lt hx.2⟩
      have e := expBound (u := fun z => -u z 0) (k := -A.v) ht (pathCont du 0).neg
        (fun z _ => ⟨_, (dp z).neg, by rw [neg_neg, neg_mul_neg]; exact (h z).low⟩)
      by_contra! hn
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hx.1) (Real.exp_pos _)).not_ge
        ((mul_nonneg (neg_nonneg.mpr hn) (Real.exp_pos _).le).trans e)
    · refine ⟨hx.1.trans_le ((pathMono du).1 ht), ?_⟩
      have e := gapBound du ht (fun z _ => h z)
      exact sub_pos.mp (pos_of_mul_pos_left
        ((mul_pos (sub_pos.mpr hx.2) (Real.exp_pos _)).trans_le e) (Real.exp_pos _).le)
  · obtain ⟨b, hb, hp⟩ := ((eventually_ge_atTop t).and
      (tn.eventually (lt_mem_nhds zero_lt_one))).exists
    have e := expBound (k := 1) hb (pathCont du 2) (fun z _ => by
      have d : HasDerivAt (fun y => u y 2) (u z 2 * u z 3) z := safeDeriv du (h z) 2
      exact ⟨_, d, by rw [one_mul]; exact mul_le_of_le_one_right (h z).hn.1 (h z).hm.2⟩)
    exact pos_of_mul_pos_left ((mul_pos hp (Real.exp_pos _)).trans_le e) (Real.exp_pos _).le

private theorem criticalPath (B : Envelope A) :
    ∃ u : ℝ → State, PathOf A u ∧ (∀ t, Safe A (u t)) ∧
      (∀ t, u t 0 ∈ Ioo 0 A.P ∧ 0 < u t 2) ∧
      Tendsto (fun t => u t 0) atBot (𝓝 A.P) ∧
      Tendsto (fun t => u t 2) atBot (𝓝 (A.N A.P)) ∧
      Tendsto (fun t => u t 0) atTop (𝓝 0) ∧
      Tendsto (fun t => u t 2) atTop (𝓝 1) := by
  obtain ⟨S⟩ := A.flow
  obtain ⟨x, hx, hs⟩ := wholeLine B S
  have h : x 0 ∈ Ioo 0 A.P := by rw [hx]; exact ⟨half_pos A.hp, half_lt_self A.hp⟩
  have du : PathOf A (S.run x) := S.vel x
  obtain ⟨pt, nt⟩ := forwardEnd S x h.2 (fun t _ => hs t)
  obtain ⟨pb, nb⟩ := backwardEnd S x h.1 hs
  exact ⟨S.run x, du, hs, interiorPath du hs (by rw [S.init]; exact h) nt, pb, nb, pt, nt⟩

private structure Coeff where
  a : ℝ
  b : ℝ
  d : ℝ
  ha : 0 < a
  ha' : a < 1
  hb : 1 < b
  hd : 0 ≤ d
  hi : b + d ≤ 2
  lo : 2 * a ≤ b + d

private def coefficients (timing : Timing) (c s h : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 < s) (hs1 : s < 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hg : 0 < linearGrowth timing c s h) : Coeff := by
  have hh : 0 ≤ s * h := mul_nonneg hs0.le hh0
  have hs : s * h ≤ s := mul_le_of_le_one_right hs0.le hh1
  have h1 := mul_nonneg (sub_nonneg.mpr hc1) hh
  have h2 := mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hs)
  refine ⟨aD timing c s h, bD timing c s h, bW timing c s h,
    sub_pos.mpr hs1, sub_lt_self _ hs0, sub_pos.mp hg,
    mul_nonneg (by linarith) (sub_nonneg.mpr hc1), ?_, ?_⟩
  · cases timing <;> simp only [bD, bW] <;> linarith [mul_nonneg hc0 hs0.le]
  · cases timing <;> simp only [aD, bD, bW] <;> linarith

namespace Coeff

variable (C : Coeff)

private def P : ℝ :=
  if C.d ≤ C.a then 1 else (C.b-1) / ((C.b-1)+(C.d-C.a))

private def F (p : ℝ) : ℝ :=
  p * (C.a*p + C.b*(1-p)) + (1-p) * (C.d*p + 1*(1-p))

private def gap (p : ℝ) := (C.a*p + C.b*(1-p)) - (C.d*p + 1*(1-p))

private def f (p : ℝ) := p * (1-p) * C.gap p

private def g (p : ℝ) := C.f p / C.F p

private lemma bounds : 0 < C.P ∧ C.P ≤ 1 := by
  unfold P
  split_ifs with h
  · exact ⟨one_pos, le_rfl⟩
  have hb := sub_pos.mpr C.hb
  have hd := sub_pos.mpr (lt_of_not_ge h)
  exact ⟨div_pos hb (add_pos hb hd), (div_le_one (add_pos hb hd)).mpr (by linarith)⟩

private lemma F_pos (p : ℝ) (hp : p ∈ Icc 0 C.P) : 0 < C.F p := by
  have h1 : 0 ≤ 1-p := sub_nonneg.mpr (hp.2.trans C.bounds.2)
  have h0 := hp.1
  rcases h0.eq_or_lt with h|h
  · simp [F, ← h]
  unfold F
  exact add_pos_of_pos_of_nonneg
    (mul_pos h (add_pos_of_pos_of_nonneg (mul_pos C.ha h)
      (mul_nonneg (zero_lt_one.trans C.hb).le h1)))
    (mul_nonneg h1 (add_nonneg (mul_nonneg C.hd h0) (mul_nonneg zero_le_one h1)))

private lemma F_lt (p : ℝ) (hp : p ∈ Ioc 0 C.P) : C.F p < 1 := by
  have h1 : 0 ≤ 1-p := sub_nonneg.mpr (hp.2.trans C.bounds.2)
  have h := mul_pos (sub_pos.mpr C.ha') (sq_pos_of_pos hp.1)
  have h' := mul_nonneg (sub_nonneg.mpr C.hi) (mul_nonneg hp.1.le h1)
  unfold F
  linarith

private lemma F_dec : AntitoneOn C.F (Icc 0 C.P) := by
  intro x hx y hy h
  have h1 := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (sub_nonneg.mpr C.hi)
    (show 0 ≤ 2-x-y by linarith [hx.2, hy.2, C.bounds.2]))
  have h2 := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (sub_nonneg.mpr C.lo)
    (add_nonneg hx.1 hy.1))
  unfold F
  linarith

private lemma f_P : C.f C.P = 0 := by
  unfold f P gap
  split_ifs with h
  · ring
  have den := add_pos (sub_pos.mpr C.hb) (sub_pos.mpr (lt_of_not_ge h))
  apply mul_eq_zero_of_right
  field_simp
  ring

private lemma g_pos (p : ℝ) (hp : p ∈ Ioo 0 C.P) : 0 < C.g p := by
  have h1 := sub_pos.mpr (hp.2.trans_le C.bounds.2)
  apply div_pos _ (C.F_pos _ (Ioo_subset_Icc_self hp))
  apply mul_pos (mul_pos hp.1 h1)
  unfold gap
  by_cases h : C.d ≤ C.a
  · linarith [mul_pos (sub_pos.mpr C.hb) h1, mul_nonneg (sub_nonneg.mpr h) hp.1.le]
  have h2 := hp.2
  rw [P, if_neg h] at h2
  have den := add_pos (sub_pos.mpr C.hb) (sub_pos.mpr (lt_of_not_ge h))
  linarith [(lt_div_iff₀ den).mp h2]

private lemma dg_bound (p : ℝ) (hp : p ∈ Icc 0 C.P) :
    ∃ j, HasDerivAt C.g j p ∧ -1 ≤ j := by
  let D := fun x => x * (C.a*x + C.b*(1-x))
  let Y := fun x => (1-x) * (C.d*x + 1*(1-x))
  let D' := (C.a*p+C.b*(1-p))+p*(C.a-C.b)
  let Y' := -(C.d*p+1*(1-p))+(1-p)*(C.d-1)
  have idp := hasDerivAt_id' p
  have dD : HasDerivAt D D' p := by
    have d := idp.mul ((idp.const_mul C.a).add ((idp.const_sub 1).const_mul C.b))
    simpa only [mul_one, mul_neg, one_mul, ← sub_eq_add_neg] using! d
  have dY : HasDerivAt Y Y' p := by
    have d := (idp.const_sub 1).mul ((idp.const_mul C.d).add ((idp.const_sub 1).const_mul 1))
    simpa only [Y, Y', mul_one, mul_neg, neg_mul, one_mul, Pi.add_apply, ← sub_eq_add_neg] using! d
  have dF : HasDerivAt C.F (D' + Y') p := dD.add dY
  have hF := C.F_pos p hp
  have dh := (dD.fun_div dF hF.ne').sub idp
  refine ⟨_, dh.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [dF.continuousAt.eventually (lt_mem_nhds hF)] with x hx
    change C.f x / C.F x = D x / C.F x - x
    have hfx : C.F x ≠ 0 := ne_of_gt hx
    field_simp
    unfold f gap F D
    ring
  · suffices 0 ≤ (D' * C.F p - D p * (D' + Y')) / C.F p ^ 2 by linarith
    apply div_nonneg _ (sq_nonneg _)
    have h0 := hp.1
    have h1 : 0 ≤ 1-p := sub_nonneg.mpr (hp.2.trans C.bounds.2)
    have H := add_nonneg (add_nonneg
      (mul_nonneg (zero_lt_one.trans C.hb).le (sq_nonneg (1-p)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) C.ha.le) h0) h1))
      (mul_nonneg (mul_nonneg C.ha.le C.hd) (sq_nonneg p))
    unfold D' Y' F D
    linarith

private def system (v r : ℝ) (hv : 0 < v) (hr : 0 < r) : Model where
  P := C.P
  v := v
  r := r
  F := C.F
  f := C.f
  g := C.g
  hp := C.bounds.1
  hP := C.bounds.2
  hv := hv
  hr := hr
  cF := by unfold F; fun_prop
  cf := by unfold f gap; fun_prop
  F0 := by simp [F]
  Fpos := C.F_pos
  Flt := C.F_lt
  Fdec := C.F_dec
  fg := fun p hp => by rw [g, mul_div_cancel₀ _ (C.F_pos _ hp).ne']
  g0 := by simp [g, f]
  gP := by simp [g, C.f_P]
  gpos := C.g_pos
  dg := C.dg_bound

end Coeff

private lemma smoothPath {u : ℝ → State} (du : PathOf A u) (h : ∀ t, Safe A (u t)) :
    ∀ i, ContDiff ℝ 2 (fun t => u t i) := by
  have cV : ContDiff ℝ 1 A.V := by
    have : ContDiff ℝ 1 A.f := A.cf
    have : ContDiff ℝ 1 A.F := A.cF
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [Model.V, Model.R] <;> fun_prop
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have hd (i : Fin 4) : Differentiable ℝ (fun t => u t i) :=
    fun t => (pathComp du t i).differentiableAt
  have eq (i : Fin 4) : deriv (fun t => u t i) = fun t => A.V (u t) i :=
    funext fun t => (safeDeriv du (h t) i).deriv
  have h1 : ContDiff ℝ 1 u := by
    rw [contDiff_pi]
    intro i
    rw [contDiff_one_iff_deriv, eq]
    exact ⟨hd i, (continuous_apply i).comp (cV.continuous.comp cu)⟩
  intro i
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨hd i, by simp, ?_⟩
  rw [eq]
  exact (contDiff_pi.mp (cV.comp h1)) i

private lemma productEquation {y d n m : ℝ → ℝ} {v : ℝ} (t R F e : ℝ)
    (hy : ∀ z, HasDerivAt y (d z) z)
    (hn : ∀ z, HasDerivAt n (n z * m z) z)
    (hd : HasDerivAt d (-R*e - (v + 2*m t)*d t) t)
    (hm : HasDerivAt m (1 - R*F - v*m t - (m t)^2) t) :
    -v * deriv (fun z => y z * n z) t - deriv (deriv (fun z => y z * n z)) t =
      n t * (R * (e + y t * F) - y t) := by
  have eq : deriv (fun z => y z * n z) =
      fun z => d z * n z + y z * (n z * m z) :=
    funext fun z => ((hy z).mul (hn z)).deriv
  have dt : HasDerivAt (fun z => d z * n z + y z * (n z * m z))
      ((-R*e - (v + 2*m t)*d t)*n t + d t*(n t*m t) +
        (d t*(n t*m t) + y t*(n t*m t*m t + n t*(1 - R*F - v*m t - (m t)^2)))) t :=
    (hd.mul (hn t)).add ((hy t).mul ((hn t).mul hm))
  rw [eq, dt.deriv]
  ring

private lemma componentEquations {u : ℝ → State} (du : PathOf A u) (h : ∀ t, Safe A (u t))
    (t : ℝ) :
    (-A.v * deriv (fun z => u z 0 * u z 2) t -
      deriv (deriv (fun z => u z 0 * u z 2)) t =
        u t 2 * (A.R (u t 2) * (A.f (u t 0) + u t 0 * A.F (u t 0)) - u t 0)) ∧
    (-A.v * deriv (fun z => (1 - u z 0) * u z 2) t -
      deriv (deriv (fun z => (1 - u z 0) * u z 2)) t =
        u t 2 * (A.R (u t 2) * (-A.f (u t 0) + (1 - u t 0) * A.F (u t 0)) - (1 - u t 0))) := by
  let p := fun z => u z 0
  let w := fun z => u z 1
  let n := fun z => u z 2
  let m := fun z => u z 3
  let R := A.R (n t)
  let F := A.F (p t)
  let e := A.f (p t)
  have dp (z) : HasDerivAt p (-w z) z := safeDeriv du (h z) 0
  have dn (z) : HasDerivAt n (n z * m z) z := safeDeriv du (h z) 2
  have dw : HasDerivAt w (R*e - (A.v + 2*m t) * w t) t := safeDeriv du (h t) 1
  have dm : HasDerivAt m (1 - R*F - A.v*m t - (m t)^2) t := safeDeriv du (h t) 3
  constructor
  · apply productEquation (v := A.v) (y := p) (d := fun z => -w z) t R F e dp dn _ dm
    have hv : -R*e - (A.v + 2*m t) * -w t = -(R*e - (A.v + 2*m t) * w t) := by ring
    rw [hv]
    exact dw.neg
  · have dq (z) : HasDerivAt (fun y => 1 - p y) (w z) z := by
      have hq := (dp z).const_sub 1
      rw [neg_neg] at hq
      exact hq
    apply productEquation (v := A.v) (d := w) t R F (-e) dq dn _ dm
    rw [neg_mul_neg]
    exact dw

private theorem toDensity (B : Envelope A) (timing : Timing) (c s h : ℝ)
    (ep : A.P = eqFreq timing c s h)
    (en : A.N A.P = eqDensity timing A.r c s h)
    (eD : ∀ p n : ℝ, 0 < n →
      n * (A.R n * (A.f p + p * A.F p) - p) =
        reactD timing A.r c s h (p*n) ((1-p)*n))
    (eW : ∀ p n : ℝ, 0 < n →
      n * (A.R n * (-A.f p + (1-p) * A.F p) - (1-p)) =
        reactW timing A.r c s h (p*n) ((1-p)*n)) :
    A.v ∈ DensityWaveSpeeds timing A.r c s h := by
  obtain ⟨u, du, safe, pos, pb, nb, pt, nt⟩ := criticalPath B
  have sm := smoothPath du safe
  have p1 (z) : u z 0 < 1 := (pos z).1.2.trans_le A.hP
  refine ⟨fun z => u z 0 * u z 2, fun z => (1 - u z 0) * u z 2,
    (sm 0).mul (sm 2), (contDiff_const.sub (sm 0)).mul (sm 2),
    fun z => ⟨mul_pos (pos z).1.1 (pos z).2, mul_pos (sub_pos.mpr (p1 z)) (pos z).2⟩,
    ⟨1, ?_⟩, ⟨1, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact mul_le_one₀ (p1 z).le (safe z).hn.1 (safe z).hn.2
  · rintro _ ⟨z, rfl⟩
    exact mul_le_one₀ (sub_le_self _ (safe z).hp.1) (safe z).hn.1 (safe z).hn.2
  · intro z
    exact (componentEquations du safe z).1.trans (eD _ _ (pos z).2)
  · intro z
    exact (componentEquations du safe z).2.trans (eW _ _ (pos z).2)
  · rw [← ep, ← en]
    exact pb.mul nb
  · rw [← ep, ← en]
    exact (pb.const_sub 1).mul nb
  · simpa using pt.mul nt
  · simpa using (pt.const_sub 1).mul nt

private lemma reactionD (timing : Timing) (r c s h p n : ℝ) (hn : 0 < n) :
    n * ((r * (1 - n) + 1) * (p * wD timing c s h p) - p) =
      reactD timing r c s h (p*n) ((1-p)*n) := by
  unfold reactD wD
  dsimp only
  rw [show p*n + (1-p)*n = n by ring]
  field_simp

private lemma reactionW (timing : Timing) (r c s h p n : ℝ) (hn : 0 < n) :
    n * ((r * (1 - n) + 1) * ((1-p) * wW timing c s h p) - (1-p)) =
      reactW timing r c s h (p*n) ((1-p)*n) := by
  unfold reactW wW
  dsimp only
  rw [show p*n + (1-p)*n = n by ring]
  field_simp
  ring

private lemma scalarEnvelope (A : Model) (timing : Timing) (c s h : ℝ)
    (ep : A.P = eqFreq timing c s h) (eg : A.g = reactInf timing c s h)
    (hinf : A.v ∈ InfWaveSpeeds timing c s h) : Nonempty (Envelope A) := by
  obtain ⟨p, h2, hp, ode, tb, tt⟩ := hinf
  rw [← ep] at hp tb
  have d1 := h2.differentiable (by norm_num)
  have d2 := h2.differentiable_deriv_two
  apply makeEnvelope A (p := p) (w := fun z => -deriv p z) hp _ _ tb tt
  · intro z
    rw [neg_neg]
    exact (d1 z).hasDerivAt
  · intro z
    rw [eg, show reactInf timing c s h (p z) - A.v * -deriv p z =
        -deriv (deriv p) z by linarith [ode z]]
    exact (d2 z).hasDerivAt.neg


end

end CriticalWave

-- Open PDE conjecture core (Klay, Girardin, Calvez, Debarre 2023): existence of a speed-v_lin
-- traveling wave for every finite growth rate r > 0 when both r = 0 and r = +inf are pulled.
open CriticalWave in
private lemma pulledSpeed_mem_densityWaveSpeeds (timing : Timing) (c s h : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 < s) (hs1 : s < 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hg : 0 < linearGrowth timing c s h)
    (hinf : IsLeast (InfWaveSpeeds timing c s h) (pulledSpeed timing c s h))
    (_hzero : IsLeast (DensityWaveSpeeds timing 0 c s h) (pulledSpeed timing c s h))
    (r : ℝ) (hr : 0 < r) :
    pulledSpeed timing c s h ∈ DensityWaveSpeeds timing r c s h := by
  -- The scalar profile alone will give the upper bound.
  have hv : 0 < pulledSpeed timing c s h := mul_pos (by norm_num) (Real.sqrt_pos.mpr hg)
  let C := coefficients timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hg
  let A := C.system _ _ hv hr
  have ep : A.P = eqFreq timing c s h := rfl
  have en : A.N A.P = eqDensity timing A.r c s h := by
    rw [eqDensity, if_neg (not_le.mpr A.hr)]
    rfl
  obtain ⟨B⟩ := scalarEnvelope A timing c s h ep rfl hinf.1
  refine toDensity B timing c s h ep en ?_ ?_
  · intro p n hn
    have e : A.f p + p * A.F p = p * wD timing c s h p := by
      change p * (1-p) * (wD timing c s h p - wW timing c s h p) +
        p * meanFitness timing c s h p = _
      unfold meanFitness
      ring
    rw [e]
    exact reactionD timing r c s h p n hn
  · intro p n hn
    have e : -A.f p + (1-p) * A.F p = (1-p) * wW timing c s h p := by
      change -(p * (1-p) * (wD timing c s h p - wW timing c s h p)) +
        (1-p) * meanFitness timing c s h p = _
      unfold meanFitness
      ring
    rw [e]
    exact reactionW timing r c s h p n hn


theorem OMA.solution : OMA.R_arxiv_2210_13935_R1.H2 := by
  unfold OMA.R_arxiv_2210_13935_R1.H2
  intro timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hg hinf hzero r hr
  exact pulledSpeed_mem_densityWaveSpeeds timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hg hinf hzero r hr
