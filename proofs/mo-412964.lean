import OMAStatements.S_mo_412964

/-!
Disproof of the injectivity claim.

* The base is the square torus, with marked point `p` and local coordinate `z`.
* `E` has the frame `j₊, j₋` off `p` and the frame `e₁ = j₊ / z`, `e₂ = (j₋ - j₊ / z) / z ^ 2` near
  `p`: a nonsplit extension of `O(2p)` by `O(p)`.  It is simple, because no holomorphic function on
  the torus has a single simple pole.
* `S` is trivial and `Q` is the determinant of `E`.
* The metric is `|j₋|² = 1`, `|j₊|² = R (|z|²)`, `⟨j₊, j₋⟩ = conj z * ψ (|z|²)` with `R' = ψ ^ 2`
  and `ψ` a cutoff profile.  This relation says exactly that the polarised form
  `j₊ ∧ ∂j₋ + j₋ ∧ ∂j₊` vanishes, so `j₊ + j₋` and `j₊ - j₋` have equal second fundamental forms.
-/

open OMA.S_mo_412964
open Bundle Set Filter Topology
open scoped Manifold ContDiff Interval

namespace OMA.Work

/-! ### Part A: the square torus -/

/-- The square torus. -/
def T : Type := UnitAddCircle × UnitAddCircle

instance : TopologicalSpace T := inferInstanceAs (TopologicalSpace (UnitAddCircle × UnitAddCircle))
instance : T2Space T := inferInstanceAs (T2Space (UnitAddCircle × UnitAddCircle))
instance : CompactSpace T := inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
instance : ConnectedSpace T := inferInstanceAs (ConnectedSpace (UnitAddCircle × UnitAddCircle))

/-- The projection from the plane. -/
noncomputable def pr (z : ℂ) : T := ((z.re : UnitAddCircle), (z.im : UnitAddCircle))

theorem continuous_pr : Continuous pr := by
  unfold pr
  exact ((AddCircle.continuous_mk' 1).comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' 1).comp Complex.continuous_im)

theorem coe_eq_coe {a b : ℝ} : (a : UnitAddCircle) = b ↔ ∃ n : ℤ, a = b + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simp at hn; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simp; linarith⟩

theorem pr_eq_pr {z w : ℂ} : pr z = pr w ↔ ∃ m n : ℤ, z = w + (m + n * Complex.I) := by
  unfold pr
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := coe_eq_coe.1 h1
    obtain ⟨n, hn⟩ := coe_eq_coe.1 h2
    exact ⟨m, n, by apply Complex.ext <;> simp [hm, hn]⟩
  · rintro ⟨m, n, rfl⟩
    refine Prod.ext (coe_eq_coe.2 ⟨m, by simp⟩) (coe_eq_coe.2 ⟨n, by simp⟩)

/-- Charts of the torus: inverses of the projection on open unit squares. -/
noncomputable def ch (a b : ℝ) : OpenPartialHomeomorph T ℂ :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) b)).symm.trans
    Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph

theorem ch_symm (a b : ℝ) (w : ℂ) : (ch a b).symm w = pr w := by
  rfl

theorem pr_ch (a b : ℝ) (y : T) : pr (ch a b y) = y := by
  refine Prod.ext ?_ ?_
  · exact AddCircle.coe_equivIco (p := (1:ℝ)) (a := a) (y := y.1)
  · exact AddCircle.coe_equivIco (p := (1:ℝ)) (a := b) (y := y.2)

theorem mem_ch_target (a b : ℝ) (w : ℂ) :
    w ∈ (ch a b).target ↔ w.re ∈ Ioo a (a + 1) ∧ w.im ∈ Ioo b (b + 1) := by
  simp [ch]

theorem mem_ch_source (a b : ℝ) (y : T) :
    y ∈ (ch a b).source ↔ y.1 ≠ (a : UnitAddCircle) ∧ y.2 ≠ (b : UnitAddCircle) := by
  simp [ch]
  exact Iff.rfl

theorem pr_mem_ch_source {a b : ℝ} {w : ℂ} (h : w ∈ (ch a b).target) : pr w ∈ (ch a b).source := by
  rw [← ch_symm a b]; exact (ch a b).map_target h

theorem ch_pr {a b : ℝ} {w : ℂ} (h : w ∈ (ch a b).target) : ch a b (pr w) = w := by
  rw [← ch_symm a b]; exact (ch a b).right_inv h

theorem gauss_small {m n : ℤ} (h : ‖(m + n * Complex.I : ℂ)‖ < 1) : m = 0 ∧ n = 0 := by
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  have h2 := (Complex.abs_im_le_norm _).trans_lt h
  simp at h1 h2
  constructor
  · have : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  · have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this

theorem ch_pr_eventually {a b : ℝ} {w : ℂ} (h : pr w ∈ (ch a b).source) :
    ∀ᶠ w' in 𝓝 w, ch a b (pr w') = w' + (ch a b (pr w) - w) := by
  have hc : ContinuousAt (fun w' => ch a b (pr w') - w') w :=
    (((ch a b).continuousAt h).comp continuous_pr.continuousAt).sub continuousAt_id
  have hb := hc.eventually (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [hb] with w' hw'
  obtain ⟨m, n, hmn⟩ := pr_eq_pr.1 (pr_ch a b (pr w'))
  obtain ⟨m', n', hmn'⟩ := pr_eq_pr.1 (pr_ch a b (pr w))
  rw [dist_eq_norm] at hw'
  have e : ch a b (pr w') - w' - (ch a b (pr w) - w)
      = ((m - m' : ℤ) + (n - n' : ℤ) * Complex.I : ℂ) := by
    rw [hmn, hmn']; push_cast; ring
  rw [e] at hw'
  obtain ⟨h1, h2⟩ := gauss_small hw'
  rw [h1, h2] at e
  simp only [Int.cast_zero, zero_mul, add_zero] at e
  linear_combination e

/-- representative of a point -/
noncomputable def rep (y : T) : ℂ := ch (-(1/2)) (-(1/2)) y

noncomputable instance : ChartedSpace ℂ T where
  atlas := range fun q : ℝ × ℝ => ch q.1 q.2
  chartAt y := ch ((rep y).re - 1/2) ((rep y).im - 1/2)
  mem_chart_source y := by
    have h : rep y ∈ (ch ((rep y).re - 1/2) ((rep y).im - 1/2)).target := by
      rw [mem_ch_target]
      constructor <;> constructor <;> linarith
    have := pr_mem_ch_source h
    rwa [rep, pr_ch] at this
  chart_mem_atlas y := ⟨((rep y).re - 1/2, (rep y).im - 1/2), rfl⟩

theorem ch_mem_atlas (a b : ℝ) : ch a b ∈ atlas ℂ T := ⟨(a, b), rfl⟩

instance : IsManifold 𝓘(ℂ) ω T := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨a', b'⟩, rfl⟩
  intro w hw
  have h2 : pr w ∈ (ch a' b').source := by
    have := hw.1
    simp only [mfld_simps] at this
    exact this.2
  apply ContDiffAt.contDiffWithinAt
  have : (fun w' => w' + (ch a' b' (pr w) - w)) =ᶠ[𝓝 w]
      (𝓘(ℂ) ∘ ((ch a b).symm ≫ₕ ch a' b') ∘ 𝓘(ℂ).symm) := by
    filter_upwards [ch_pr_eventually h2] with w' hw'
    simp [ch_symm, hw']
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq this.symm

theorem contMDiff_pr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω pr := by
  intro w
  have hs := mem_chart_source ℂ (pr w)
  rw [contMDiffAt_iff_target_of_mem_source hs]
  refine ⟨continuous_pr.continuousAt, ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := chart_mem_atlas ℂ (pr w)
  have h2 : pr w ∈ (ch a b).source := by simpa only [← hab] using hs
  have : (fun w' => w' + (ch a b (pr w) - w)) =ᶠ[𝓝 w] (extChartAt 𝓘(ℂ) (pr w) ∘ pr) := by
    filter_upwards [ch_pr_eventually h2] with w' hw'
    simp [← hab, hw']
  apply ContMDiffAt.congr_of_eventuallyEq _ this.symm
  exact (contDiffAt_id.add contDiffAt_const).contMDiffAt

theorem not_simplyConnected_T : ¬ SimplyConnectedSpace T := by
  intro h
  let γ : Path (pr 0) (pr 0) :=
    { toFun := fun t => pr ((t : ℝ) : ℂ)
      continuous_toFun := continuous_pr.comp (by fun_prop)
      source' := by simp
      target' := by
        rw [pr_eq_pr]; exact ⟨1, 0, by simp⟩ }
  have hh := SimplyConnectedSpace.paths_homotopic γ (Path.refl _)
  let q : C(T, UnitAddCircle) := ⟨fun y => y.1, continuous_fst⟩
  have hh2 := ContinuousMap.HomotopicRel.comp_continuousMap hh q
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1:ℝ)) := AddCircle.isCoveringMap_coe 1
  have h0 : (q.comp (γ : C(unitInterval, T))) 0 = ((0 : ℝ) : AddCircle (1:ℝ)) := by
    change ((((0:unitInterval):ℝ):ℂ).re : AddCircle (1:ℝ)) = _
    simp
  have h1 : (q.comp ((Path.refl (pr 0)) : C(unitInterval, T))) 0 = ((0 : ℝ) : AddCircle (1:ℝ)) := by
    change (((0:ℂ).re : ℝ) : AddCircle (1:ℝ)) = _
    simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hh2 0 h0 h1
  have e0 : (⟨fun t => (t : ℝ), by fun_prop⟩ : C(unitInterval, ℝ)) = cov.liftPath _ 0 h0 := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, by simp⟩
    funext t
    change _ = ((((t:unitInterval):ℝ):ℂ).re : AddCircle (1:ℝ))
    simp
  have e1 : (⟨fun t => (0 : ℝ), by fun_prop⟩ : C(unitInterval, ℝ)) = cov.liftPath _ 0 h1 := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, by simp⟩
    funext t
    change _ = (((0:ℂ).re : ℝ) : AddCircle (1:ℝ))
    simp
  have key' : (cov.liftPath (q.comp (γ : C(unitInterval, T))) 0 h0) 1
      = (cov.liftPath (q.comp ((Path.refl (pr 0)) : C(unitInterval, T))) 0 h1) 1 := key
  rw [← e0, ← e1] at key'
  simp at key'

theorem rep_mem (y : T) : (rep y).re ∈ Ico (-(1/2) : ℝ) (1/2) ∧ (rep y).im ∈ Ico (-(1/2) : ℝ) (1/2) := by
  have h1 := (AddCircle.equivIco (1:ℝ) (-(1/2)) y.1).2
  have h2 := (AddCircle.equivIco (1:ℝ) (-(1/2)) y.2).2
  constructor
  · refine ⟨h1.1, h1.2.trans_eq (by norm_num)⟩
  · refine ⟨h2.1, h2.2.trans_eq (by norm_num)⟩

theorem pr_rep (y : T) : pr (rep y) = y := pr_ch _ _ y

theorem zero_mem_target : (0 : ℂ) ∈ (ch (-(1/2)) (-(1/2))).target := by
  rw [mem_ch_target]; constructor <;> constructor <;> norm_num

theorem rep_pr_near : ∀ᶠ w in 𝓝 (0 : ℂ), rep (pr w) = w := by
  filter_upwards [(ch (-(1/2)) (-(1/2))).open_target.mem_nhds zero_mem_target] with w hw
  exact ch_pr hw

theorem pr_eq_zero_of_small {w : ℂ} (h1 : |w.re| ≤ 1/2) (h2 : |w.im| ≤ 1/2) (h : pr w = pr 0) :
    w = 0 := by
  obtain ⟨m, n, hmn⟩ := pr_eq_pr.1 h
  rw [zero_add] at hmn
  have e1 : w.re = m := by rw [hmn]; simp
  have e2 : w.im = n := by rw [hmn]; simp
  rw [e1] at h1
  rw [e2] at h2
  have h1' : |(m:ℝ)| < 1 := by linarith
  have h2' : |(n:ℝ)| < 1 := by linarith
  have m0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1')
  have n0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2')
  rw [hmn, m0, n0]; simp

theorem kernel_pos : 0 < ∫ x in (-(1/2) : ℝ)..(1/2), (x ^ 2 + 1/4 : ℝ)⁻¹ := by
  apply intervalIntegral.intervalIntegral_pos_of_pos
  · apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  · intro x; positivity
  · norm_num

theorem frac_aux (A B d r : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (h : A + d = B) :
    r / B - r / A = -(d * r) * (A * B)⁻¹ := by
  obtain rfl : d = B - A := by rw [← h]; ring
  field_simp
  ring

/-- The residue argument: a doubly periodic function has no single simple pole. -/
theorem residue_zero (F G : ℂ → ℂ) (r : ℂ) (h1 : ∀ w, F (w + 1) = F w)
    (h2 : ∀ w, F (w + Complex.I) = F w)
    (hG : ∀ w : ℂ, w ≠ 0 → G w = F w - r / w)
    (hd : DifferentiableOn ℂ G ([[(-(1/2) : ℝ), 1/2]] ×ℂ [[(-(1/2) : ℝ), 1/2]])) : r = 0 := by
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    (-(1/2) - Complex.I / 2) (1/2 + Complex.I / 2) (by simpa using hd)
  have hc := hd.continuousOn
  have z1 : (-(1/2) - Complex.I / 2 : ℂ).re = -(1/2) := by simp
  have z2 : (-(1/2) - Complex.I / 2 : ℂ).im = -(1/2) := by simp
  have z3 : (1/2 + Complex.I / 2 : ℂ).re = 1/2 := by simp
  have z4 : (1/2 + Complex.I / 2 : ℂ).im = 1/2 := by simp
  rw [z1, z2, z3, z4] at key
  have i1 : ∀ c : ℝ, c ∈ [[(-(1/2) : ℝ), 1/2]] →
      IntervalIntegrable (fun x : ℝ => G (x + c * Complex.I)) MeasureTheory.volume (-(1/2)) (1/2) := by
    intro c hc'
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    rw [Complex.mem_reProdIm]
    constructor
    · have e : ((x : ℂ) + c * Complex.I).re = x := by simp
      simpa only [mem_preimage, e] using hx
    · have e : ((x : ℂ) + c * Complex.I).im = c := by simp
      simpa only [mem_preimage, e] using hc'
  have i2 : ∀ c : ℝ, c ∈ [[(-(1/2) : ℝ), 1/2]] →
      IntervalIntegrable (fun y : ℝ => G (c + y * Complex.I)) MeasureTheory.volume (-(1/2)) (1/2) := by
    intro c hc'
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro x hx
    rw [Complex.mem_reProdIm]
    constructor
    · have e : ((c : ℂ) + x * Complex.I).re = c := by simp
      simpa only [mem_preimage, e] using hc'
    · have e : ((c : ℂ) + x * Complex.I).im = x := by simp
      simpa only [mem_preimage, e] using hx
  have ml : (-(1/2) : ℝ) ∈ [[(-(1/2) : ℝ), 1/2]] := left_mem_uIcc
  have mr : (1/2 : ℝ) ∈ [[(-(1/2) : ℝ), 1/2]] := right_mem_uIcc
  have e1 : ∀ x : ℝ, G (x + ((-(1/2) : ℝ) : ℂ) * Complex.I) - G (x + ((1/2 : ℝ) : ℂ) * Complex.I)
      = (-(Complex.I * r)) * (((x ^ 2 + 1/4 : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro x
    have n1 : (x + ((-(1/2) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have n2 : (x + ((1/2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    rw [hG _ n1, hG _ n2, ← h2 (x + ((-(1/2) : ℝ) : ℂ) * Complex.I)]
    have : (x + ((-(1/2) : ℝ) : ℂ) * Complex.I + Complex.I) = x + ((1/2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    have n4 : (((x ^ 2 + 1/4 : ℝ)⁻¹ : ℝ) : ℂ)
        = ((x + ((-(1/2) : ℝ) : ℂ) * Complex.I) * (x + ((1/2 : ℝ) : ℂ) * Complex.I))⁻¹ := by
      push_cast; congr 1; linear_combination (1/4 : ℂ) * Complex.I_sq
    rw [n4]
    linear_combination frac_aux _ _ Complex.I r n1 n2 this
  have e2 : ∀ x : ℝ, G (((1/2 : ℝ) : ℂ) + x * Complex.I) - G (((-(1/2) : ℝ) : ℂ) + x * Complex.I)
      = (-r) * (((x ^ 2 + 1/4 : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro x
    have n1 : (((-(1/2) : ℝ) : ℂ) + x * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have n2 : (((1/2 : ℝ) : ℂ) + x * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [hG _ n1, hG _ n2, ← h1 (((-(1/2) : ℝ) : ℂ) + x * Complex.I)]
    have : (((-(1/2) : ℝ) : ℂ) + x * Complex.I + 1) = ((1/2 : ℝ) : ℂ) + x * Complex.I := by
      push_cast; ring
    rw [this]
    have n4 : (((x ^ 2 + 1/4 : ℝ)⁻¹ : ℝ) : ℂ)
        = -((((-(1/2) : ℝ) : ℂ) + x * Complex.I) * (((1/2 : ℝ) : ℂ) + x * Complex.I))⁻¹ := by
      rw [← inv_neg]
      push_cast; congr 1; linear_combination (x:ℂ)^2 * Complex.I_sq
    rw [n4]
    linear_combination -frac_aux _ _ 1 r n1 n2 this
  have s1 := intervalIntegral.integral_sub (i1 _ ml) (i1 _ mr)
  have s2 := intervalIntegral.integral_sub (i2 _ mr) (i2 _ ml)
  simp only [e1] at s1
  simp only [e2] at s2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at s1 s2
  have kp := kernel_pos
  set J : ℝ := ∫ x in (-(1/2) : ℝ)..(1/2), (x ^ 2 + 1/4 : ℝ)⁻¹ with hJ
  have key2 : (-(Complex.I * r)) * (J : ℂ) + Complex.I * ((-r) * (J : ℂ)) = 0 := by
    rw [s1, s2]
    simp only [smul_eq_mul] at key
    linear_combination key
  have key3 : (Complex.I * (J : ℂ)) * r = 0 := by linear_combination (-1/2 : ℂ) * key2
  rcases mul_eq_zero.1 key3 with h | h
  · exfalso
    rcases mul_eq_zero.1 h with h | h
    · exact Complex.I_ne_zero h
    · exact kp.ne' (by exact_mod_cast h)
  · exact h

open Classical in
/-- On the torus, a holomorphic function off one point with at most a simple pole is constant. -/
theorem T_key (f h : T → ℂ) (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f {pr 0}ᶜ)
    (hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h (pr 0))
    (hfh : ∀ᶠ y in 𝓝 (pr 0), y ≠ pr 0 → f y = h y / rep y) :
    ∃ c, ∀ y, y ≠ pr 0 → f y = c := by
  set F : ℂ → ℂ := f ∘ pr with hF
  set H : ℂ → ℂ := h ∘ pr with hH
  have dF : ∀ w, pr w ≠ pr 0 → DifferentiableAt ℂ F w := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (pr w) := hf.contMDiffAt (isOpen_compl_singleton.mem_nhds hw)
    exact ((h1.comp w contMDiff_pr.contMDiffAt).contDiffAt).differentiableAt (by simp)
  have dH : ∀ᶠ w in 𝓝 (0:ℂ), DifferentiableAt ℂ H w := by
    have h1 : ContDiffAt ℂ ω H 0 := (hh.comp (0:ℂ) contMDiff_pr.contMDiffAt).contDiffAt
    filter_upwards [h1.analyticAt.eventually_analyticAt] with w hw using hw.differentiableAt
  have near : ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → F w = H w / w := by
    filter_upwards [continuous_pr.continuousAt.eventually hfh, rep_pr_near] with w h1 h2 h3
    have : pr w ≠ pr 0 := by
      intro h4
      have h5 := rep_pr_near.self_of_nhds
      exact h3 (by rw [← h2, h4, h5])
    have := h1 this
    rw [h2] at this
    exact this
  let G : ℂ → ℂ := fun w => if w = 0 then deriv H 0 else F w - H 0 / w
  have hG0 : G =ᶠ[𝓝 0] dslope H 0 := by
    filter_upwards [near] with w hw
    by_cases h0 : w = 0
    · simp [G, h0]
    · simp only [G, if_neg h0]
      rw [hw h0, dslope_of_ne _ h0, slope_def_field]
      field_simp
      simp
      ring
  have dG0 : DifferentiableAt ℂ G 0 := by
    have h1 : DifferentiableOn ℂ (dslope H 0) {w | DifferentiableAt ℂ H w} :=
      (Complex.differentiableOn_dslope dH).2 (fun w hw => DifferentiableAt.differentiableWithinAt hw)
    exact (h1.differentiableAt dH).congr_of_eventuallyEq hG0
  have hGne : ∀ w : ℂ, w ≠ 0 → G w = F w - H 0 / w := fun w hw => by simp [G, hw]
  have r0 : H 0 = 0 := by
    apply residue_zero F G (H 0) _ _ hGne
    · intro w hw
      by_cases h0 : w = 0
      · rw [h0]; exact dG0.differentiableWithinAt
      · rw [Complex.mem_reProdIm, uIcc_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2)] at hw
        have h1 : pr w ≠ pr 0 := fun h => h0 (pr_eq_zero_of_small (abs_le.2 hw.1) (abs_le.2 hw.2) h)
        have h2 : DifferentiableAt ℂ (fun w => F w - H 0 / w) w :=
          (dF w h1).sub ((differentiableAt_const _).div differentiableAt_id h0)
        apply DifferentiableAt.differentiableWithinAt
        apply h2.congr_of_eventuallyEq
        filter_upwards [isOpen_compl_singleton.mem_nhds h0] with w' hw' using hGne w' hw'
    · intro w
      have : pr (w + 1) = pr w := pr_eq_pr.2 ⟨1, 0, by simp⟩
      simp [F, this]
    · intro w
      have : pr (w + Complex.I) = pr w := pr_eq_pr.2 ⟨0, 1, by simp⟩
      simp [F, this]
  let φ : T → ℂ := fun y => if y = pr 0 then deriv H 0 else f y
  let Φ : ℂ → ℂ := φ ∘ pr
  have dΦ0 : DifferentiableAt ℂ Φ 0 := by
    apply dG0.congr_of_eventuallyEq
    filter_upwards [rep_pr_near] with w hw
    by_cases h0 : w = 0
    · simp [Φ, φ, G, h0]
    · have : pr w ≠ pr 0 := by
        intro h4
        have h5 := rep_pr_near.self_of_nhds
        exact h0 (by rw [← hw, h4, h5])
      simp [Φ, φ, G, h0, this, r0, F]
  have dΦ : Differentiable ℂ Φ := by
    intro w
    by_cases h0 : pr w = pr 0
    · obtain ⟨m, n, hmn⟩ := pr_eq_pr.1 h0
      have e : Φ = fun w' => Φ (w' - w) := by
        funext w'
        have : pr w' = pr (w' - w) := pr_eq_pr.2 ⟨m, n, by rw [hmn]; ring⟩
        simp only [Φ, Function.comp, this]
      rw [e]
      have h1 : DifferentiableAt ℂ Φ (w - w) := by rw [sub_self]; exact dΦ0
      exact DifferentiableAt.comp (g := Φ) (f := fun w' => w' - w) w h1
        (differentiableAt_id.sub_const w)
    · apply (dF w h0).congr_of_eventuallyEq
      filter_upwards [(isOpen_compl_singleton.preimage continuous_pr).mem_nhds h0] with w' hw'
      have : pr w' ≠ pr 0 := hw'
      simp [Φ, φ, this, F]
  have hb : Bornology.IsBounded (range Φ) := by
    have hK : IsCompact (Φ '' Metric.closedBall 0 1) :=
      (isCompact_closedBall _ _).image dΦ.continuous
    refine hK.isBounded.subset ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨rep (pr w), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      obtain ⟨h1, h2⟩ := rep_mem (pr w)
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have a1 := abs_le.2 ⟨h1.1, h1.2.le⟩
      have a2 := abs_le.2 ⟨h2.1, h2.2.le⟩
      linarith
    · simp only [Φ, Function.comp, pr_rep]
  refine ⟨Φ 0, fun y hy => ?_⟩
  have := dΦ.apply_eq_apply_of_bounded hb (rep y) 0
  rw [← this]
  simp [Φ, φ, pr_rep, hy]


/-! ### Part B: bundles on the torus glued at one point -/

/-- The marked point. -/
noncomputable def p : T := pr 0

/-- The coordinate neighbourhood of the marked point. -/
def V : Set T := (ch (-(1/2)) (-(1/2))).source

theorem isOpen_V : IsOpen V := (ch (-(1/2)) (-(1/2))).open_source

theorem p_mem_V : p ∈ V := pr_mem_ch_source zero_mem_target

theorem rep_p : rep p = 0 := rep_pr_near.self_of_nhds

theorem rep_ne {y : T} (h : y ≠ p) : rep y ≠ 0 := by
  intro h1
  apply h
  rw [← pr_rep y, h1]
  rfl

theorem rep_hol : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω rep V :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (ch_mem_atlas _ _))

theorem rep_holAt {y : T} (h : y ∈ V) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω rep y :=
  rep_hol.contMDiffAt (isOpen_V.mem_nhds h)

theorem rep_far {x : T} (hx : x ∉ V) : ∀ᶠ y in 𝓝 x, 1/4 < ‖rep y‖ := by
  have hK : IsCompact (pr '' Metric.closedBall 0 (1/4)) :=
    (isCompact_closedBall _ _).image continuous_pr
  have hsub : pr '' Metric.closedBall 0 (1/4) ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    apply pr_mem_ch_source
    rw [mem_ch_target]
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
    constructor <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h => hx (hsub h))] with y hy
  by_contra h
  exact hy ⟨rep y, by rw [mem_closedBall_zero_iff]; exact not_lt.1 h, pr_rep y⟩

instance neBot_p : (𝓝[≠] p).NeBot := by
  have h : Tendsto pr (𝓝[≠] 0) (𝓝[≠] p) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨(continuous_pr.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [rep_pr_near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h1 h2 h3
    apply h2
    have h3' : pr w = p := h3
    rw [mem_singleton_iff, ← h1, h3', rep_p]
  exact h.neBot

theorem lim_eq {h : T → ℂ} {c : ℂ} (hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h p)
    (he : ∀ᶠ y in 𝓝 p, y ≠ p → h y = c) : h p = c := by
  have h1 : Tendsto h (𝓝[≠] p) (𝓝 (h p)) := hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto h (𝓝[≠] p) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h3 h4
    exact (h3 h4).symm
  exact tendsto_nhds_unique h1 h2

section Core
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Gluing data at the marked point. -/
structure Glue (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  M : T → F →L[ℂ] F
  N : T → F →L[ℂ] F
  hM : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F →L[ℂ] F) ω M (V ∩ {p}ᶜ)
  hN : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F →L[ℂ] F) ω N (V ∩ {p}ᶜ)
  hNM : ∀ y, y ≠ p → ∀ v, N y (M y v) = v
  hMN : ∀ y, y ≠ p → ∀ v, M y (N y v) = v

open Classical in
/-- The vector bundle core of gluing data: `false` is the complement of the point. -/
noncomputable def Glue.core (Z : Glue F) : VectorBundleCore ℂ T F Bool where
  baseSet i := if i then V else {p}ᶜ
  isOpen_baseSet i := by
    cases i
    · simp
    · simpa using isOpen_V
  indexAt x := if x = p then true else false
  mem_baseSet_at x := by
    by_cases h : x = p
    · simp [h, p_mem_V]
    · simp [h]
  coordChange i j y := match i, j with
    | false, true => Z.M y
    | true, false => Z.N y
    | false, false => ContinuousLinearMap.id ℂ F
    | true, true => ContinuousLinearMap.id ℂ F
  coordChange_self i x _ v := by cases i <;> rfl
  continuousOn_coordChange i j := by
    cases i <;> cases j
    · exact continuousOn_const
    · refine Z.hM.continuousOn.mono ?_
      rintro y ⟨h1, h2⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
    · refine Z.hN.continuousOn.mono ?_
      rintro y ⟨h1, h2⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
    · exact continuousOn_const
  coordChange_comp i j k x hx v := by
    cases i <;> cases j <;> cases k <;> simp at hx ⊢
    · exact Z.hNM x (by tauto) v
    · exact Z.hMN x (by tauto) v

instance (Z : Glue F) : Z.core.IsContMDiff 𝓘(ℂ) ω where
  contMDiffOn_coordChange i j := by
    cases i <;> cases j
    · exact contMDiffOn_const
    · refine Z.hM.mono ?_
      rintro y ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · refine Z.hN.mono ?_
      rintro y ⟨h1, h2⟩
      exact ⟨h1, h2⟩
    · exact contMDiffOn_const

/-- The bundle of gluing data. -/
abbrev Glue.B (Z : Glue F) : T → Type := Z.core.Fiber

open Classical in
/-- The frame coordinates near the marked point. -/
noncomputable def Glue.cc (Z : Glue F) (σ : T → F) (y : T) : F := if y = p then σ y else Z.M y (σ y)

theorem Glue.cc_p (Z : Glue F) (σ : T → F) : Z.cc σ p = σ p := by simp [Glue.cc]

theorem Glue.cc_ne (Z : Glue F) (σ : T → F) {y : T} (h : y ≠ p) : Z.cc σ y = Z.M y (σ y) := by
  simp [Glue.cc, h]

theorem Glue.at_ne (Z : Glue F) (σ : ∀ x, Z.B x) {x : T} (h : x ≠ p) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (fun x => TotalSpace.mk' F x (σ x)) x ↔
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F) ω (fun y => (σ y : F)) x := by
  rw [contMDiffAt_section]
  apply Filter.EventuallyEq.contMDiffAt_iff
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with y hy
  have hy' : y ≠ p := hy
  change Z.core.coordChange (Z.core.indexAt y) (Z.core.indexAt x) y (σ y) = σ y
  simp only [Glue.core, if_neg h, if_neg hy']
  rfl

theorem Glue.at_p (Z : Glue F) (σ : ∀ x, Z.B x) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (fun x => TotalSpace.mk' F x (σ x)) p ↔
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F) ω (Z.cc σ) p := by
  rw [contMDiffAt_section]
  apply Filter.EventuallyEq.contMDiffAt_iff
  refine Filter.Eventually.of_forall fun y => ?_
  change Z.core.coordChange (Z.core.indexAt y) (Z.core.indexAt p) y (σ y) = _
  by_cases hy : y = p
  · subst hy
    simp only [Glue.core, Glue.cc, if_true]
    rfl
  · simp only [Glue.core, Glue.cc, if_neg hy, if_true]
    exact (if_neg hy).symm

theorem Glue.sec_iff (Z : Glue F) (σ : ∀ x, Z.B x) {U : Set T} (hU : IsOpen U) :
    HolSectionOn F Z.B U σ ↔
      (∀ x ∈ U, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F) ω (fun y => (σ y : F)) x) ∧
      (p ∈ U → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F) ω (Z.cc σ) p) := by
  constructor
  · intro h
    exact ⟨fun x hx hne => (Z.at_ne σ hne).1 (h.contMDiffAt (hU.mem_nhds hx)),
      fun hp => (Z.at_p σ).1 (h.contMDiffAt (hU.mem_nhds hp))⟩
  · rintro ⟨h1, h2⟩ x hx
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : x = p
    · subst h; exact (Z.at_p σ).2 (h2 hx)
    · exact (Z.at_ne σ h).2 (h1 x hx h)

end Core

/-- Two by two matrices as operators. -/
noncomputable def mk2 (a b c d : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  a • (ContinuousLinearMap.inl ℂ ℂ ℂ ∘L ContinuousLinearMap.fst ℂ ℂ ℂ)
  + b • (ContinuousLinearMap.inl ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ ℂ ℂ)
  + c • (ContinuousLinearMap.inr ℂ ℂ ℂ ∘L ContinuousLinearMap.fst ℂ ℂ ℂ)
  + d • (ContinuousLinearMap.inr ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem mk2_apply (a b c d : ℂ) (v : ℂ × ℂ) :
    mk2 a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  simp [mk2]

theorem mk2_hol {a b c d : T → ℂ} {s : Set T} (ha : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω a s)
    (hb : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω b s) (hc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω c s)
    (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω d s) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ →L[ℂ] ℂ × ℂ) ω (fun y => mk2 (a y) (b y) (c y) (d y)) s := by
  unfold mk2
  exact (((ha.smul contMDiffOn_const).add (hb.smul contMDiffOn_const)).add
    (hc.smul contMDiffOn_const)).add (hd.smul contMDiffOn_const)

theorem comp_hol {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (φ : ℂ → F)
    (hφ : ∀ z, z ≠ 0 → ContDiffAt ℂ ω φ z) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F) ω (fun y => φ (rep y)) (V ∩ {p}ᶜ) := by
  rintro y ⟨h1, h2⟩
  apply ContMDiffAt.contMDiffWithinAt
  exact (hφ _ (rep_ne h2)).contMDiffAt.comp y (rep_holAt h1)

/-- The rank two bundle. -/
noncomputable def ZE : Glue (ℂ × ℂ) where
  M y := mk2 (rep y) 1 0 (rep y ^ 2)
  N y := mk2 (rep y)⁻¹ (-((rep y)⁻¹ ^ 3)) 0 ((rep y)⁻¹ ^ 2)
  hM := mk2_hol (rep_hol.mono inter_subset_left) contMDiffOn_const contMDiffOn_const
    (comp_hol (fun z => z ^ 2) (fun z _ => by fun_prop))
  hN := mk2_hol (comp_hol (fun z => z⁻¹) (fun z hz => by fun_prop (disch := exact hz)))
    (comp_hol (fun z => -(z⁻¹ ^ 3)) (fun z hz => by fun_prop (disch := exact hz)))
    contMDiffOn_const
    (comp_hol (fun z => z⁻¹ ^ 2) (fun z hz => by fun_prop (disch := exact hz)))
  hNM y hy v := by
    have := rep_ne hy
    simp only [mk2_apply]
    refine Prod.ext ?_ ?_ <;> field_simp <;> ring
  hMN y hy v := by
    have := rep_ne hy
    simp only [mk2_apply]
    refine Prod.ext ?_ ?_ <;> field_simp <;> ring

/-- The quotient line bundle. -/
noncomputable def ZQ : Glue ℂ where
  M y := (rep y ^ 3) • ContinuousLinearMap.id ℂ ℂ
  N y := ((rep y)⁻¹ ^ 3) • ContinuousLinearMap.id ℂ ℂ
  hM := comp_hol (fun z => (z ^ 3) • ContinuousLinearMap.id ℂ ℂ) (fun z _ => by fun_prop)
  hN := comp_hol (fun z => (z⁻¹ ^ 3) • ContinuousLinearMap.id ℂ ℂ)
    (fun z hz => by fun_prop (disch := exact hz))
  hNM y hy v := by
    have := rep_ne hy
    simp; field_simp
  hMN y hy v := by
    have := rep_ne hy
    simp; field_simp


/-! ### Part C: simplicity and the two extensions -/

theorem ZE_cc_ne (σ : T → ℂ × ℂ) {y : T} (h : y ≠ p) :
    ZE.cc σ y = (rep y * (σ y).1 + (σ y).2, rep y ^ 2 * (σ y).2) := by
  rw [Glue.cc_ne _ _ h]
  simp [ZE, mk2_apply]

theorem ZQ_cc_ne (σ : T → ℂ) {y : T} (h : y ≠ p) : ZQ.cc σ y = rep y ^ 3 * σ y := by
  rw [Glue.cc_ne _ _ h]
  simp [ZQ]

theorem V_near : ∀ᶠ y in 𝓝 p, y ∈ V := isOpen_V.mem_nhds p_mem_V

theorem key_const (f h : T → ℂ) (hf : ∀ x, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x)
    (hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h p) (hfh : ∀ y, y ≠ p → f y = h y / rep y) :
    ∃ c, ∀ y, y ≠ p → f y = c :=
  T_key f h (fun x hx => (hf x hx).contMDiffWithinAt) hh (Filter.Eventually.of_forall hfh)

theorem rep_pow_hol (n : ℕ) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => rep y ^ n) p :=
  (rep_holAt p_mem_V).pow n

theorem fst_hol {f : T → ℂ × ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω f x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (f y).1) x :=
  (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (n := ω)).contMDiff.contMDiffAt.comp x h

theorem snd_hol {f : T → ℂ × ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω f x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (f y).2) x :=
  (contDiff_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (n := ω)).contMDiff.contMDiffAt.comp x h

theorem pair_hol {f g : T → ℂ} {x : T} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x)
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun y => (f y, g y)) x := hf.prodMk_space hg

open Classical in
/-- The bundle is simple. -/
theorem simple_E : IsSimpleBundle (ℂ × ℂ) ZE.B := by
  intro T' hT
  let A : T → ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := T'
  have hA : ∀ y (a b : ℂ), A y (a, b) = a • A y (1, 0) + b • A y (0, 1) := by
    intro y a b
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  -- constant frames off the point
  have cst : ∀ v : ℂ × ℂ, ∀ x, x ≠ p →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun y => A y v) x := by
    intro v x hx
    have h1 : HolSectionOn (ℂ × ℂ) ZE.B {p}ᶜ (fun _ => (v : ℂ × ℂ)) := by
      refine (ZE.sec_iff _ isOpen_compl_singleton).2 ?_
      exact ⟨fun _ _ _ => contMDiffAt_const, fun h => absurd rfl h⟩
    have h2 := (ZE.sec_iff _ isOpen_compl_singleton).1 (hT _ isOpen_compl_singleton _ h1)
    exact h2.1 x hx hx
  -- frame at the point
  have frm : ∀ v : ℂ × ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω
      (ZE.cc (fun y => A y (if y = p then v else ZE.N y v))) p := by
    intro v
    have h1 : HolSectionOn (ℂ × ℂ) ZE.B V (fun y => (if y = p then v else ZE.N y v : ℂ × ℂ)) := by
      refine (ZE.sec_iff _ isOpen_V).2 ?_
      constructor
      · intro x hx hne
        have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun y => ZE.N y v) x := by
          have h4 := ZE.hN.contMDiffAt ((isOpen_V.inter isOpen_compl_singleton).mem_nhds ⟨hx, hne⟩)
          exact h4.clm_apply contMDiffAt_const
        apply h3.congr_of_eventuallyEq
        filter_upwards [isOpen_compl_singleton.mem_nhds hne] with y hy
        exact if_neg hy
      · intro _
        have : (ZE.cc fun y => (if y = p then v else ZE.N y v : ℂ × ℂ)) = fun _ => v := by
          funext y
          by_cases hy : y = p
          · subst hy; rw [Glue.cc_p]; simp
          · rw [Glue.cc_ne _ _ hy, if_neg hy, ZE.hMN y hy]
        rw [this]
        exact contMDiffAt_const
    have h2 := (ZE.sec_iff _ isOpen_V).1 (hT _ isOpen_V _ h1)
    exact h2.2 p_mem_V
  let α : T → ℂ := fun y => (A y (1, 0)).1
  let γ : T → ℂ := fun y => (A y (1, 0)).2
  let β : T → ℂ := fun y => (A y (0, 1)).1
  let δ : T → ℂ := fun y => (A y (0, 1)).2
  have hα : ∀ x, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω α x := fun x hx => fst_hol (cst _ x hx)
  have hγ : ∀ x, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ x := fun x hx => snd_hol (cst _ x hx)
  have hβ : ∀ x, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω β x := fun x hx => fst_hol (cst _ x hx)
  have hδ : ∀ x, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω δ x := fun x hx => snd_hol (cst _ x hx)
  set f1 := ZE.cc (fun y => A y (if y = p then ((1, 0) : ℂ × ℂ) else ZE.N y (1, 0))) with hf1
  set f2 := ZE.cc (fun y => A y (if y = p then ((0, 1) : ℂ × ℂ) else ZE.N y (0, 1))) with hf2
  have m11 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (f1 y).1) p := fst_hol (frm _)
  have m21 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (f1 y).2) p := snd_hol (frm _)
  have m12 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (f2 y).1) p := fst_hol (frm _)
  have m22 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (f2 y).2) p := snd_hol (frm _)
  have N1 : ∀ y, ZE.N y (1, 0) = ((rep y)⁻¹, 0) := by intro y; simp [ZE, mk2_apply]
  have N2 : ∀ y, ZE.N y (0, 1) = (-((rep y)⁻¹ ^ 3), (rep y)⁻¹ ^ 2) := by
    intro y; simp [ZE, mk2_apply]
  have e1 : ∀ y, y ≠ p → f1 y = (α y + γ y / rep y, rep y * γ y) := by
    intro y hy
    have hz := rep_ne hy
    rw [hf1, ZE_cc_ne _ hy, if_neg hy, N1, hA]
    refine Prod.ext ?_ ?_ <;> simp [α, γ] <;> field_simp
  have e2 : ∀ y, y ≠ p → f2 y
      = (-α y / rep y ^ 2 + β y / rep y - γ y / rep y ^ 3 + δ y / rep y ^ 2,
          -γ y / rep y + δ y) := by
    intro y hy
    have hz := rep_ne hy
    rw [hf2, ZE_cc_ne _ hy, if_neg hy, N2, hA]
    refine Prod.ext ?_ ?_ <;> simp [α, γ, β, δ] <;> field_simp <;> ring
  obtain ⟨c0, hc0⟩ := key_const γ _ hγ m21 (fun y hy => by
    have hz := rep_ne hy
    rw [e1 y hy]; field_simp)
  obtain ⟨a0, ha0⟩ := key_const α (fun y => rep y * (f1 y).1 - c0) hα
    (((rep_holAt p_mem_V).mul m11).sub contMDiffAt_const) (fun y hy => by
      have hz := rep_ne hy
      rw [e1 y hy, ← hc0 y hy]; field_simp; ring)
  obtain ⟨d0, hd0⟩ := key_const δ (fun y => rep y * (f2 y).2 + c0) hδ
    (((rep_holAt p_mem_V).mul m22).add contMDiffAt_const) (fun y hy => by
      have hz := rep_ne hy
      rw [e2 y hy, ← hc0 y hy]; field_simp; ring)
  have c00 : c0 = 0 := by
    have := lim_eq (c := c0) (((rep_holAt p_mem_V).mul (m11.sub (contMDiffAt_const (c := a0)))))
      (Filter.Eventually.of_forall fun y hy => by
        have hz := rep_ne hy
        simp only [Pi.mul_apply, Pi.sub_apply]
        rw [e1 y hy, ha0 y hy, hc0 y hy]; field_simp; ring)
    simpa [rep_p] using this.symm
  obtain ⟨b0, hb0⟩ := key_const β (fun y => rep y ^ 2 * (f2 y).1 + (a0 - d0)) hβ
    (((rep_pow_hol 2).mul m12).add contMDiffAt_const) (fun y hy => by
      have hz := rep_ne hy
      rw [e2 y hy, ha0 y hy, hd0 y hy, hc0 y hy, c00]; field_simp; ring)
  have ad : d0 = a0 := by
    have := lim_eq (c := d0 - a0) (((rep_pow_hol 2).mul m12).sub
      ((rep_holAt p_mem_V).mul (contMDiffAt_const (c := b0))))
      (Filter.Eventually.of_forall fun y hy => by
        have hz := rep_ne hy
        simp only [Pi.mul_apply, Pi.sub_apply]
        rw [e2 y hy, ha0 y hy, hd0 y hy, hc0 y hy, hb0 y hy, c00]; field_simp; ring)
    simp [rep_p] at this
    linear_combination -this
  have b00 : b0 = 0 := by
    have := lim_eq (c := b0) ((rep_holAt p_mem_V).mul m12)
      (Filter.Eventually.of_forall fun y hy => by
        have hz := rep_ne hy
        simp only [Pi.mul_apply]
        rw [e2 y hy, ha0 y hy, hd0 y hy, hc0 y hy, hb0 y hy, c00, ad]; field_simp; ring)
    simpa [rep_p] using this.symm
  have p11 := lim_eq (c := a0) m11 (Filter.Eventually.of_forall fun y hy => by
    rw [e1 y hy, ha0 y hy, hc0 y hy, c00]; simp)
  have p21 := lim_eq (c := 0) m21 (Filter.Eventually.of_forall fun y hy => by
    rw [e1 y hy, hc0 y hy, c00]; simp)
  have p12 := lim_eq (c := 0) m12 (Filter.Eventually.of_forall fun y hy => by
    rw [e2 y hy, ha0 y hy, hd0 y hy, hc0 y hy, hb0 y hy, c00, b00, ad]; simp; ring)
  have p22 := lim_eq (c := a0) m22 (Filter.Eventually.of_forall fun y hy => by
    rw [e2 y hy, hd0 y hy, hc0 y hy, c00, ad]; simp)
  have q1 : A p (1, 0) = (a0, 0) := by
    have : f1 p = A p (1, 0) := by rw [hf1, Glue.cc_p]; simp
    rw [← this]; exact Prod.ext p11 p21
  have q2 : A p (0, 1) = (0, a0) := by
    have : f2 p = A p (0, 1) := by rw [hf2, Glue.cc_p]; simp
    rw [← this]; exact Prod.ext p12 p22
  refine ⟨a0, fun x v => ?_⟩
  change A x (v : ℂ × ℂ) = a0 • (v : ℂ × ℂ)
  obtain ⟨a, b⟩ : ℂ × ℂ := v
  rw [hA]
  by_cases hx : x = p
  · subst hx; rw [q1, q2]
    change a • ((a0, 0) : ℂ × ℂ) + b • ((0, a0) : ℂ × ℂ) = (a0 * a, a0 * b)
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · have r1 : A x (1, 0) = (a0, 0) := Prod.ext (ha0 x hx) ((hc0 x hx).trans c00)
    have r2 : A x (0, 1) = (0, a0) := Prod.ext ((hb0 x hx).trans b00) ((hd0 x hx).trans ad)
    rw [r1, r2]
    change a • ((a0, 0) : ℂ × ℂ) + b • ((0, a0) : ℂ × ℂ) = (a0 * a, a0 * b)
    refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The trivial line bundle, playing the role of `S`. -/
abbrev SB : T → Type := Bundle.Trivial T ℂ

theorem SB_sec {U : Set T} (s : ∀ x, SB x) :
    HolSectionOn ℂ SB U s ↔ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun x => (s x : ℂ)) U := by
  unfold HolSectionOn
  refine forall₂_congr fun x hx => ?_
  rw [contMDiffWithinAt_section]
  rfl

open Classical in
/-- The two embeddings (`e = 1` and `e = -1`). -/
noncomputable def jm (e : ℂ) (x : T) : ℂ →ₗ[ℂ] ℂ × ℂ :=
  if x = p then (e • LinearMap.id).prod 0 else LinearMap.id.prod (e • LinearMap.id)

theorem jm_p (e s : ℂ) : jm e p s = (e * s, 0) := by simp [jm]

theorem jm_ne (e s : ℂ) {x : T} (h : x ≠ p) : jm e x s = (s, e * s) := by simp [jm, h]

open Classical in
/-- The two quotient maps. -/
noncomputable def gm (e : ℂ) (x : T) : ℂ × ℂ →ₗ[ℂ] ℂ :=
  if x = p then e • LinearMap.snd ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ - e • LinearMap.fst ℂ ℂ ℂ

theorem gm_p (e : ℂ) (v : ℂ × ℂ) : gm e p v = e * v.2 := by simp [gm]

theorem gm_ne (e : ℂ) (v : ℂ × ℂ) {x : T} (h : x ≠ p) : gm e x v = v.2 - e * v.1 := by
  simp [gm, h]

/-- The embedding as a bundle map. -/
noncomputable def jB (e : ℂ) : ∀ x, SB x →ₗ[ℂ] ZE.B x := fun x => jm e x

/-- The quotient as a bundle map. -/
noncomputable def gB (e : ℂ) : ∀ x, ZE.B x →ₗ[ℂ] ZQ.B x := fun x => gm e x

theorem ext_B (e : ℂ) (he : e * e = 1) : IsExtension (S := SB) (E := ZE.B) (Q := ZQ.B)
    (jB e) (gB e) where
  hol_j := by
    intro U hU s hs
    rw [SB_sec] at hs
    rw [ZE.sec_iff _ hU]
    constructor
    · intro x hx hne
      have hs' := hs.contMDiffAt (hU.mem_nhds hx)
      apply (pair_hol hs' ((contMDiffAt_const (c := e)).mul hs')).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with y hy
      exact jm_ne e (s y) hy
    · intro hp
      have hs' := hs.contMDiffAt (hU.mem_nhds hp)
      have hz := rep_holAt p_mem_V
      have h1 := pair_hol ((hz.mul hs').add ((contMDiffAt_const (c := e)).mul hs'))
        ((rep_pow_hol 2).mul ((contMDiffAt_const (c := e)).mul hs'))
      apply h1.congr_of_eventuallyEq
      refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y = p
      · subst hy
        refine (Glue.cc_p _ _).trans ?_
        refine (jm_p e (s p)).trans ?_
        simp [rep_p]
      · refine (ZE_cc_ne _ hy).trans ?_
        have : (jB e y (s y) : ℂ × ℂ) = ((s y : ℂ), e * (s y : ℂ)) := jm_ne e (s y) hy
        rw [this]
        rfl
  hol_g := by
    intro U hU σ hσ
    rw [ZE.sec_iff _ hU] at hσ
    rw [ZQ.sec_iff _ hU]
    constructor
    · intro x hx hne
      have h1 := hσ.1 x hx hne
      apply ((snd_hol h1).sub ((contMDiffAt_const (c := e)).mul (fst_hol h1))).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with y hy
      exact gm_ne e (σ y) hy
    · intro hp
      have h1 := hσ.2 hp
      have hz := rep_holAt p_mem_V
      have h2 := ((hz.add (contMDiffAt_const (c := e))).mul (snd_hol h1)).sub
        ((contMDiffAt_const (c := e)).mul ((rep_pow_hol 2).mul (fst_hol h1)))
      apply h2.congr_of_eventuallyEq
      refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y = p
      · subst hy
        refine (Glue.cc_p _ _).trans ?_
        refine (gm_p e (σ p)).trans ?_
        have hc : (ZE.cc σ p : ℂ × ℂ) = (σ p : ℂ × ℂ) := Glue.cc_p _ _
        simp [rep_p]
        exact Or.inl (congrArg Prod.snd hc.symm)
      · refine (ZQ_cc_ne _ hy).trans ?_
        have : (gB e y (σ y) : ℂ) = (σ y : ℂ × ℂ).2 - e * (σ y : ℂ × ℂ).1 := gm_ne e (σ y) hy
        rw [this]
        have hc : (ZE.cc σ y : ℂ × ℂ) = (rep y * (σ y : ℂ × ℂ).1 + (σ y : ℂ × ℂ).2,
          rep y ^ 2 * (σ y : ℂ × ℂ).2) := ZE_cc_ne _ hy
        have h5 := congrArg Prod.fst hc
        have h6 := congrArg Prod.snd hc
        simp only [Pi.mul_apply, Pi.add_apply]
        linear_combination (-(rep y + e)) * h6 + e * rep y ^ 2 * h5
  inj x := by
    have h : Function.Injective (jm e x) := by
      intro s t hst
      have he0 : e ≠ 0 := fun h => by simp [h] at he
      by_cases hx : x = p
      · subst hx
        rw [jm_p, jm_p] at hst
        exact mul_left_cancel₀ he0 (congrArg Prod.fst hst)
      · rw [jm_ne _ _ hx, jm_ne _ _ hx] at hst
        exact congrArg Prod.fst hst
    exact h
  surj x := by
    have h : Function.Surjective (gm e x) := by
      intro q
      by_cases hx : x = p
      · subst hx
        exact ⟨(0, e * q), by rw [gm_p]; linear_combination q * he⟩
      · exact ⟨(0, q), by rw [gm_ne _ _ hx]; simp⟩
    exact h
  exact x := by
    have h : LinearMap.range (jm e x) = LinearMap.ker (gm e x) := by
      ext v
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      by_cases hx : x = p
      · subst hx
        rw [gm_p]
        constructor
        · rintro ⟨s, rfl⟩; rw [jm_p]; simp
        · intro h
          have he0 : e ≠ 0 := fun h => by simp [h] at he
          have h2 : v.2 = 0 := (mul_eq_zero.1 h).resolve_left he0
          refine ⟨e * v.1, ?_⟩
          rw [jm_p]
          exact Prod.ext (by dsimp only; linear_combination v.1 * he) h2.symm
      · rw [gm_ne _ _ hx]
        constructor
        · rintro ⟨s, rfl⟩; rw [jm_ne _ _ hx]; simp
        · intro h
          refine ⟨v.1, ?_⟩
          rw [jm_ne _ _ hx]
          exact Prod.ext rfl (by dsimp only; linear_combination -h)
    exact h


/-! ### Part D: the radial profile of the metric -/

/-- The cutoff profile. -/
noncomputable def ps (x : ℝ) : ℝ := Real.smoothTransition (2 - 32 * x) * (1 - x ^ 2)

/-- Its squared primitive. -/
noncomputable def Rr (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, ps t ^ 2

theorem ps_smooth : ContDiff ℝ ∞ ps := by
  unfold ps
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

theorem ps_near {x : ℝ} (h : x ≤ 1/32) : ps x = 1 - x ^ 2 := by
  rw [ps, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem ps_far {x : ℝ} (h : 1/16 ≤ x) : ps x = 0 := by
  rw [ps, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem ps_nonneg {x : ℝ} (h0 : 0 ≤ x) : 0 ≤ ps x := by
  by_cases h : 1/16 ≤ x
  · rw [ps_far h]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (by nlinarith)

theorem ps_anti {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : ps y ≤ ps x := by
  by_cases hy : 1/16 ≤ y
  · rw [ps_far hy]; exact ps_nonneg h0
  · unfold ps
    apply mul_le_mul (Real.smoothTransition.monotone (by linarith)) (by nlinarith) (by nlinarith)
      (Real.smoothTransition.nonneg _)

theorem ps_lt_one {x : ℝ} (h0 : 0 < x) : ps x < 1 := by
  by_cases h : 1/16 ≤ x
  · rw [ps_far h]; exact one_pos
  · have h1 := Real.smoothTransition.le_one (2 - 32 * x)
    have h2 := Real.smoothTransition.nonneg (2 - 32 * x)
    unfold ps
    have h3 : 0 < 1 - x ^ 2 := by nlinarith
    calc _ ≤ 1 * (1 - x ^ 2) := mul_le_mul_of_nonneg_right h1 h3.le
      _ < 1 := by nlinarith [pow_pos h0 2]

theorem Rr_deriv (x : ℝ) : HasDerivAt Rr (ps x ^ 2) x := by
  have hc : Continuous (fun t => ps t ^ 2) := ps_smooth.continuous.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem Rr_smooth : ContDiff ℝ ∞ Rr := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (Rr_deriv x).differentiableAt, ?_⟩
  have : deriv Rr = fun x => ps x ^ 2 := by funext x; exact (Rr_deriv x).deriv
  rw [this]
  exact ps_smooth.pow 2

theorem Rr_gap {x : ℝ} (h : 0 < x) : 0 < Rr x - x * ps x ^ 2 := by
  have hc : Continuous (fun t => ps t ^ 2) := ps_smooth.continuous.pow 2
  have h1 : Rr x - x * ps x ^ 2 = ∫ t in (0:ℝ)..x, (ps t ^ 2 - ps x ^ 2) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by simp)]
    simp [Rr]
  rw [h1]
  apply intervalIntegral.integral_pos h (hc.sub continuous_const).continuousOn
  · intro t ht
    have := ps_anti ht.1.le ht.2
    have h2 := ps_nonneg h.le
    change 0 ≤ ps t ^ 2 - ps x ^ 2
    nlinarith
  · refine ⟨0, ⟨le_rfl, h.le⟩, ?_⟩
    have h2 := ps_nonneg h.le
    have h3 := ps_lt_one h
    change 0 < ps 0 ^ 2 - ps x ^ 2
    rw [ps_near (by norm_num : (0:ℝ) ≤ 1/32)]
    nlinarith

theorem Rr_far {x : ℝ} (h : 1/16 ≤ x) : Rr x = Rr (1/16) := by
  have hc : Continuous (fun t => ps t ^ 2) := ps_smooth.continuous.pow 2
  have h1 : Rr x - Rr (1/16) = ∫ t in (1/16:ℝ)..x, ps t ^ 2 :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have h2 : ∫ t in (1/16:ℝ)..x, ps t ^ 2 = ∫ t in (1/16:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h] at ht
    simp [ps_far ht.1]
  rw [h2] at h1
  simp at h1
  linarith

theorem Rr_near {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1/32) :
    Rr x = x * (1 - 2/3 * x ^ 2 + x ^ 4 / 5) := by
  have h1 : Rr x = ∫ t in (0:ℝ)..x, (1 - t ^ 2) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h0] at ht
    simp only
    rw [ps_near (ht.2.trans h)]
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t - 2/3 * t ^ 3 + t ^ 5 / 5)]
  · ring
  · intro t _
    have := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (2/3))).add
      ((hasDerivAt_pow 5 t).div_const 5))
    exact this.congr_deriv (by norm_num; ring)
  · apply Continuous.intervalIntegrable; fun_prop

/-! ### Part E: the operator `∂` -/

/-- `f` is real differentiable at `x` with `∂f = a dz` in the preferred chart. -/
def HD (f : T → ℂ) (a : ℂ) (x : T) : Prop :=
  ∃ L : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x L ∧
    ∀ v : ℂ, (L v - Complex.I * L (Complex.I * v)) / 2 = a * v

theorem HD.del_eq {f : T → ℂ} {a : ℂ} {x : T} (h : HD f a x) (v : ℂ) :
    del f x v = a * v := by
  obtain ⟨L, h1, h2⟩ := h
  rw [← h2 v]
  unfold del realDiff
  rw [h1.mfderiv]

theorem HD.congr {f g : T → ℂ} {a : ℂ} {x : T} (h : HD f a x) (hfg : g =ᶠ[𝓝 x] f) : HD g a x := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1.congr_of_eventuallyEq hfg, h2⟩

theorem HD.of_eq {f : T → ℂ} {a b : ℂ} {x : T} (h : HD f a x) (hab : a = b) : HD f b x := hab ▸ h

theorem HD.const (c : ℂ) (x : T) : HD (fun _ => c) 0 x :=
  ⟨0, hasMFDerivAt_const _ _, fun v => by simp⟩

theorem HD.add {f g : T → ℂ} {a b : ℂ} {x : T} (hf : HD f a x) (hg : HD g b x) :
    HD (fun y => f y + g y) (a + b) x := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨L', h1', h2'⟩ := hg
  refine ⟨L + L', h1.add h1', fun v => ?_⟩
  have e1 := h2 v
  have e2 := h2' v
  simp only [add_apply]
  linear_combination e1 + e2

theorem HD.mul {f g : T → ℂ} {a b : ℂ} {x : T} (hf : HD f a x) (hg : HD g b x) :
    HD (fun y => f y * g y) (a * g x + f x * b) x := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨L', h1', h2'⟩ := hg
  refine ⟨f x • L' + g x • L, h1.mul h1', fun v => ?_⟩
  have e1 := h2 v
  have e2 := h2' v
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination g x * e1 + f x * e2

/-- Real differentiability of a holomorphic function. -/
theorem hol_deriv {f : T → ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) :
    ∃ a : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
      ((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ)) := by
  have h1 := (h.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.2
  simp only [writtenInExtChartAt, extChartAt, mfld_simps, hasFDerivWithinAt_univ] at h2
  set L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x with hL
  refine ⟨L 1, h1.1, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, mfld_simps, hasFDerivWithinAt_univ]
  have h3 := h2.restrictScalars ℝ
  have h4 : (ContinuousLinearMap.mul ℝ ℂ (L 1) : ℂ →L[ℝ] ℂ) = L.restrictScalars ℝ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h5 := L.map_smul v 1
    simp only [smul_eq_mul, mul_one] at h5
    change L 1 * v = L v
    rw [h5, mul_comm]
  rw [h4]
  exact h3

theorem HD.hol {f : T → ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) : ∃ a, HD f a x := by
  obtain ⟨a, ha⟩ := hol_deriv h
  refine ⟨a, _, ha, fun v => ?_⟩
  simp only [ContinuousLinearMap.mul_apply']
  linear_combination (-(a * v) / 2) * Complex.I_sq

theorem HD.conj_hol {f : T → ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) :
    HD (fun y => starRingEnd ℂ (f y)) 0 x := by
  obtain ⟨a, ha⟩ := hol_deriv h
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => starRingEnd ℂ z) (f x)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := (Complex.conjCLE.hasFDerivAt).hasMFDerivAt
  refine ⟨_, h1.comp x ha, fun v => ?_⟩
  change (starRingEnd ℂ (a * v) - Complex.I * starRingEnd ℂ (a * (Complex.I * v))) / 2 = 0 * v
  simp only [map_mul, Complex.conj_I]
  linear_combination ((starRingEnd ℂ a) * (starRingEnd ℂ v) / 2) * Complex.I_sq

theorem HD.radial {f : T → ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) {a : ℂ} (hf : HD f a x)
    {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (Complex.normSq (f x))) :
    HD (fun y => ((g (Complex.normSq (f y)) : ℝ) : ℂ)) (g' * starRingEnd ℂ (f x) * a) x := by
  obtain ⟨b, hb⟩ := hol_deriv h
  have hab : b = a := by
    obtain ⟨L, h1, h2⟩ := hf
    have h3 : L = ContinuousLinearMap.mul ℝ ℂ b := hasMFDerivAt_unique h1 hb
    have h4 := h2 1
    rw [h3] at h4
    simp only [ContinuousLinearMap.mul_apply'] at h4
    linear_combination h4 + (b / 2) * Complex.I_sq
  subst hab
  set w := f x with hw
  have hn : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM : ℂ →L[ℝ] ℝ) w := by
    have h1 := ((Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))).add
      ((Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w)))
    have h2 : (fun z : ℂ => Complex.normSq z) = (fun z => Complex.reCLM z * Complex.reCLM z
        + Complex.imCLM z * Complex.imCLM z) := by
      funext z; simp [Complex.normSq_apply]
    rw [h2]
    refine h1.congr_fderiv ?_
    ext v
    simp
    ring
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp w (hg.hasFDerivAt.comp w hn)).hasMFDerivAt
  refine ⟨_, h1.comp x hb, fun v => ?_⟩
  change ((((2 * w.re * (b * v).re + 2 * w.im * (b * v).im) * g' : ℝ) : ℂ)
    - Complex.I * (((2 * w.re * (b * (Complex.I * v)).re
      + 2 * w.im * (b * (Complex.I * v)).im) * g' : ℝ) : ℂ)) / 2 = _
  have e1 : b * (Complex.I * v) = Complex.I * (b * v) := by ring
  have e2 : g' * starRingEnd ℂ w * b * v = g' * (starRingEnd ℂ w * (b * v)) := by ring
  rw [e1, e2]
  generalize b * v = u
  apply Complex.ext <;> simp <;> ring


/-! ### Part F: the hermitian metric -/

/-- Sesquilinear form with given matrix. -/
noncomputable def herm (a b c d : ℂ) : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => starRingEnd ℂ v.1 * w.1 * a + starRingEnd ℂ v.1 * w.2 * b
      + starRingEnd ℂ v.2 * w.1 * c + starRingEnd ℂ v.2 * w.2 * d)
    (by intro u v w; simp; ring) (by intro c u v; simp; ring)
    (by intro u v w; simp; ring) (by intro c u v; simp; ring)

theorem herm_apply (a b c d : ℂ) (v w : ℂ × ℂ) : herm a b c d v w =
    starRingEnd ℂ v.1 * w.1 * a + starRingEnd ℂ v.1 * w.2 * b
      + starRingEnd ℂ v.2 * w.1 * c + starRingEnd ℂ v.2 * w.2 * d := rfl

/-- squared radius -/
noncomputable def nr (y : T) : ℝ := Complex.normSq (rep y)

/-- `|j₊|²` -/
noncomputable def RT (y : T) : ℂ := ((Rr (nr y) : ℝ) : ℂ)

/-- the cutoff on the torus -/
noncomputable def PT (y : T) : ℂ := ((ps (nr y) : ℝ) : ℂ)

theorem nr_pos {y : T} (h : y ≠ p) : 0 < nr y := Complex.normSq_pos.2 (rep_ne h)

theorem conj_RT (y : T) : starRingEnd ℂ (RT y) = RT y := Complex.conj_ofReal _
theorem conj_PT (y : T) : starRingEnd ℂ (PT y) = PT y := Complex.conj_ofReal _

theorem zz (y : T) : starRingEnd ℂ (rep y) * rep y = (nr y : ℂ) := by
  rw [mul_comm, Complex.mul_conj]; rfl

open Classical in
/-- The metric in the preferred trivialisations. -/
noncomputable def KT (y : T) : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ :=
  if y = p then herm 1 0 0 (4/3)
  else herm (RT y) (starRingEnd ℂ (rep y) * PT y) (rep y * PT y) 1

theorem KT_p : KT p = herm 1 0 0 (4/3) := by simp [KT]

theorem KT_ne {y : T} (h : y ≠ p) :
    KT y = herm (RT y) (starRingEnd ℂ (rep y) * PT y) (rep y * PT y) 1 := by simp [KT, h]

/-- The metric in the frame at the marked point. -/
theorem KT_near : ∀ᶠ y in 𝓝 p, ∀ σ τ : T → ℂ × ℂ, KT y (σ y) (τ y) =
    herm (1 - 2/3 * (nr y : ℂ) ^ 2 + (nr y : ℂ) ^ 4 / 5)
      (starRingEnd ℂ (rep y) ^ 2 * (-1/3 - (nr y : ℂ) ^ 2 / 5))
      (rep y ^ 2 * (-1/3 - (nr y : ℂ) ^ 2 / 5))
      (4/3 + (nr y : ℂ) ^ 2 / 5) (ZE.cc σ y) (ZE.cc τ y) := by
  have hc : ContinuousAt nr p := Complex.continuous_normSq.continuousAt.comp
    (rep_holAt p_mem_V).continuousAt
  have h0 : nr p = 0 := by simp [nr, rep_p]
  have h1 : ∀ᶠ y in 𝓝 p, nr y < 1/32 := by
    apply hc.eventually_lt continuousAt_const
    rw [h0]; norm_num
  filter_upwards [h1] with y hy σ τ
  by_cases h : y = p
  · subst h
    rw [KT_p, Glue.cc_p, Glue.cc_p, h0, rep_p]
    simp [herm_apply]
  · rw [KT_ne h, ZE_cc_ne _ h, ZE_cc_ne _ h, herm_apply, herm_apply]
    have hn := zz y
    have e1 : RT y = (nr y : ℂ) * (1 - 2/3 * (nr y : ℂ) ^ 2 + (nr y : ℂ) ^ 4 / 5) := by
      rw [RT, Rr_near (nr_pos h).le hy.le]; push_cast; ring
    have e2 : PT y = 1 - (nr y : ℂ) ^ 2 := by rw [PT, ps_near hy.le]; push_cast; ring
    rw [e1, e2, ← hn]
    simp only [map_add, map_mul, map_pow]
    ring

/-- real smoothness -/
def RS (f : T → ℂ) (x : T) : Prop := ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x

theorem RS.add {f g : T → ℂ} {x : T} (hf : RS f x) (hg : RS g x) : RS (fun y => f y + g y) x :=
  ContMDiffAt.add hf hg

theorem RS.mul {f g : T → ℂ} {x : T} (hf : RS f x) (hg : RS g x) : RS (fun y => f y * g y) x := by
  have h : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1 * q.2) := contDiff_fst.mul contDiff_snd
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => q.1 * q.2) x
    h.contMDiff.contMDiffAt (ContMDiffAt.prodMk_space hf hg)

theorem RS.const (c : ℂ) (x : T) : RS (fun _ => c) x := contMDiffAt_const

theorem RS.comp {f : T → ℂ} {x : T} (hf : RS f x) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    RS (fun y => g (f y)) x := hg.contMDiff.contMDiffAt.comp x hf

theorem RS.conj {f : T → ℂ} {x : T} (hf : RS f x) : RS (fun y => starRingEnd ℂ (f y)) x :=
  hf.comp Complex.conjCLE.contDiff

theorem RS.hol {f : T → ℂ} {x : T} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) : RS f x := by
  unfold RS
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [extChartAt, mfld_simps, contDiffWithinAt_univ] at h2 ⊢
  exact (h2.restrict_scalars ℝ).of_le le_top

theorem RS.radial {f : T → ℂ} {x : T} (hf : RS f x) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    RS (fun y => ((g (Complex.normSq (f y)) : ℝ) : ℂ)) x := by
  apply hf.comp (g := fun z => ((g (Complex.normSq z) : ℝ) : ℂ))
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    have : (fun z : ℂ => Complex.normSq z) = fun z => Complex.reCLM z * Complex.reCLM z
        + Complex.imCLM z * Complex.imCLM z := by funext z; simp [Complex.normSq_apply]
    rw [this]
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp (hg.comp h1)

theorem RS.herm {a b c d : T → ℂ} {σ τ : T → ℂ × ℂ} {x : T} (ha : RS a x) (hb : RS b x)
    (hc : RS c x) (hd : RS d x) (h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω σ x)
    (h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω τ x) :
    RS (fun y => herm (a y) (b y) (c y) (d y) (σ y) (τ y)) x := by
  simp only [herm_apply]
  have s1 := (RS.hol (fst_hol h1)).conj
  have s2 := (RS.hol (snd_hol h1)).conj
  have t1 := RS.hol (fst_hol h2)
  have t2 := RS.hol (snd_hol h2)
  exact ((((s1.mul t1).mul ha).add ((s1.mul t2).mul hb)).add ((s2.mul t1).mul hc)).add
    ((s2.mul t2).mul hd)

theorem far_const {x : T} (hx : x ∉ V) :
    ∀ᶠ y in 𝓝 x, RT y = ((Rr (1/16) : ℝ) : ℂ) ∧ PT y = 0 := by
  filter_upwards [rep_far hx] with y hy
  have h1 : 1/16 ≤ nr y := by
    rw [nr, Complex.normSq_eq_norm_sq]; nlinarith
  exact ⟨by rw [RT, Rr_far h1], by rw [PT, ps_far h1]; simp⟩

theorem RS_coef {x : T} (hx : x ≠ p) : RS RT x ∧ RS (fun y => starRingEnd ℂ (rep y) * PT y) x ∧
    RS (fun y => rep y * PT y) x := by
  by_cases h : x ∈ V
  · have h1 := RS.hol (rep_holAt h)
    have h2 : RS PT x := h1.radial ps_smooth
    exact ⟨h1.radial Rr_smooth, h1.conj.mul h2, h1.mul h2⟩
  · have h3 := far_const h
    refine ⟨?_, ?_, ?_⟩
    · exact (RS.const ((Rr (1/16) : ℝ) : ℂ) x).congr_of_eventuallyEq (h3.mono fun y hy => hy.1)
    · exact (RS.const 0 x).congr_of_eventuallyEq (h3.mono fun y hy => by simp [hy.2])
    · exact (RS.const 0 x).congr_of_eventuallyEq (h3.mono fun y hy => by simp [hy.2])

theorem gap_ne {y : T} (h : y ≠ p) : 0 < Rr (nr y) - nr y * ps (nr y) ^ 2 := Rr_gap (nr_pos h)

theorem KT_conj (y : T) (v w : ℂ × ℂ) : starRingEnd ℂ (KT y v w) = KT y w v := by
  by_cases h : y = p
  · subst h
    have h1 : starRingEnd ℂ (4/3 : ℂ) = 4/3 := by
      rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
    rw [KT_p, herm_apply, herm_apply]
    simp only [map_add, map_mul, Complex.conj_conj, map_one, map_zero, h1]
    ring
  · rw [KT_ne h, herm_apply, herm_apply]
    simp only [map_add, map_mul, Complex.conj_conj, conj_RT, conj_PT, map_one]
    ring

theorem KT_pos (y : T) (v : ℂ × ℂ) (hv : v ≠ 0) : 0 < (KT y v v).re := by
  by_cases h : y = p
  · subst h
    rw [KT_p, herm_apply]
    have e : starRingEnd ℂ v.1 * v.1 * 1 + starRingEnd ℂ v.1 * v.2 * 0
        + starRingEnd ℂ v.2 * v.1 * 0 + starRingEnd ℂ v.2 * v.2 * (4/3)
        = ((Complex.normSq v.1 + Complex.normSq v.2 * (4/3) : ℝ) : ℂ) := by
      have h1 := Complex.mul_conj v.1
      have h2 := Complex.mul_conj v.2
      push_cast
      rw [← h1, ← h2]; ring
    rw [e, Complex.ofReal_re]
    have h1 := Complex.normSq_nonneg v.1
    have h2 := Complex.normSq_nonneg v.2
    by_cases h3 : v.1 = 0
    · have h4 : v.2 ≠ 0 := fun h4 => hv (Prod.ext h3 h4)
      have := Complex.normSq_pos.2 h4
      linarith
    · have := Complex.normSq_pos.2 h3
      linarith
  · rw [KT_ne h, herm_apply]
    have e : starRingEnd ℂ v.1 * v.1 * RT y + starRingEnd ℂ v.1 * v.2 * (starRingEnd ℂ (rep y) * PT y)
        + starRingEnd ℂ v.2 * v.1 * (rep y * PT y) + starRingEnd ℂ v.2 * v.2 * 1
        = ((Complex.normSq (v.2 + rep y * PT y * v.1)
          + (Rr (nr y) - nr y * ps (nr y) ^ 2) * Complex.normSq v.1 : ℝ) : ℂ) := by
      have h1 := Complex.mul_conj v.1
      have h2 := Complex.mul_conj (v.2 + rep y * PT y * v.1)
      push_cast
      rw [← h1, ← h2, ← zz y]
      simp only [map_add, map_mul, conj_PT]
      change _ = _ + (RT y - _ * PT y ^ 2) * _
      ring
    rw [e, Complex.ofReal_re]
    have h1 := Complex.normSq_nonneg (v.2 + rep y * PT y * v.1)
    have h2 := gap_ne h
    by_cases h3 : v.1 = 0
    · have h4 : v.2 ≠ 0 := fun h4 => hv (Prod.ext h3 h4)
      have := Complex.normSq_pos.2 h4
      simp [h3]
      simpa using h4
    · have := mul_pos h2 (Complex.normSq_pos.2 h3)
      linarith

theorem RS_nr : RS (fun y => (nr y : ℂ)) p :=
  (RS.hol (rep_holAt p_mem_V)).radial (g := fun t => t) contDiff_id

/-- The hermitian metric. -/
noncomputable def KM : HermitianMetric (ℂ × ℂ) ZE.B where
  form x := KT x
  conj_symm x v w := KT_conj x v w
  pos x v hv := KT_pos x v hv
  smooth := by
    intro U hU σ τ hσ hτ x hx
    have hσ' := (ZE.sec_iff _ hU).1 hσ
    have hτ' := (ZE.sec_iff _ hU).1 hτ
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : x = p
    · subst h
      have hn := RS_nr
      have hz := RS.hol (rep_holAt p_mem_V)
      have hn2 : RS (fun y => -1/3 - (nr y : ℂ) ^ 2 / 5) p :=
        hn.comp (g := fun z => -1/3 - z ^ 2 / 5) (by fun_prop)
      have key := RS.herm
        (hn.comp (g := fun z => 1 - 2/3 * z ^ 2 + z ^ 4 / 5) (by fun_prop))
        ((hz.conj.comp (g := fun z => z ^ 2) (by fun_prop)).mul hn2)
        ((hz.comp (g := fun z => z ^ 2) (by fun_prop)).mul hn2)
        (hn.comp (g := fun z => 4/3 + z ^ 2 / 5) (by fun_prop)) (hσ'.2 hx) (hτ'.2 hx)
      apply ContMDiffAt.congr_of_eventuallyEq key
      filter_upwards [KT_near] with y hy
      exact hy σ τ
    · obtain ⟨h1, h2, h3⟩ := RS_coef h
      have key := RS.herm h1 h2 h3 (RS.const 1 x) (hσ'.1 x hx h) (hτ'.1 x hx h)
      apply ContMDiffAt.congr_of_eventuallyEq key
      filter_upwards [isOpen_compl_singleton.mem_nhds h] with y hy
      change KT y (σ y) (τ y) = _
      rw [KT_ne hy]

/-! ### Part G: the two second fundamental forms agree -/

/-- The derivatives of the metric coefficients off the marked point. -/
theorem coef_deriv (x : T) (hx : x ≠ p) : ∃ r q₁ q₂ : ℂ, HD RT r x ∧
    HD (fun y => starRingEnd ℂ (rep y) * PT y) q₁ x ∧ HD (fun y => rep y * PT y) q₂ x ∧
    r + rep x * PT x * q₁ = starRingEnd ℂ (rep x) * PT x * q₂ := by
  by_cases h : x ∈ V
  · have hz := rep_holAt h
    obtain ⟨a, ha⟩ := HD.hol hz
    have h1 : HD RT _ x := HD.radial hz ha (Rr_deriv (nr x))
    have h2 : HD PT _ x := HD.radial hz ha
      ((ps_smooth.differentiable (by simp)).differentiableAt (x := nr x)).hasDerivAt
    refine ⟨_, _, _, h1, (HD.conj_hol hz).mul h2, ha.mul h2, ?_⟩
    push_cast
    change (PT x) ^ 2 * _ * _ + _ = _
    ring
  · have h3 := far_const h
    have h4 : PT x = 0 := h3.self_of_nhds.2
    refine ⟨0, 0, 0, ?_, ?_, ?_, by ring⟩
    · exact (HD.const ((Rr (1/16) : ℝ) : ℂ) x).congr (h3.mono fun y hy => hy.1)
    · exact (HD.const 0 x).congr (h3.mono fun y hy => by simp [hy.2])
    · exact (HD.const 0 x).congr (h3.mono fun y hy => by simp [hy.2])

/-- The common value of the second fundamental forms. -/
theorem kappa_exists : ∃ κ : T → ℂ, κ p = 0 ∧ ∀ x, x ≠ p → ∃ r q₁ q₂ : ℂ, HD RT r x ∧
    HD (fun y => starRingEnd ℂ (rep y) * PT y) q₁ x ∧ HD (fun y => rep y * PT y) q₂ x ∧
    r + rep x * PT x * q₁ = starRingEnd ℂ (rep x) * PT x * q₂ ∧
    κ x = (RT x * q₂ - rep x * PT x * r - q₁) / (RT x - nr x * PT x ^ 2) := by
  classical
  choose! r q₁ q₂ h1 h2 h3 h4 using coef_deriv
  refine ⟨fun x => if x = p then 0 else
    (RT x * q₂ x - rep x * PT x * r x - q₁ x) / (RT x - nr x * PT x ^ 2), by simp, fun x hx => ?_⟩
  exact ⟨r x, q₁ x, q₂ x, h1 x hx, h2 x hx, h3 x hx, h4 x hx, by simp [hx]⟩

/-- The common second fundamental form. -/
noncomputable def bB (κ : T → ℂ) : ∀ x, TangentSpace 𝓘(ℂ) x →ₗ[ℂ] SB x →ₗ[ℂ] ZQ.B x :=
  fun x => (LinearMap.mul ℂ ℂ).comp (κ x • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

theorem bB_apply (κ : T → ℂ) (x : T) (v s : ℂ) :
    (bB κ x v s : ℂ) = κ x * v * s := rfl

theorem chern_p (e : ℂ) (s : T → ℂ) (s' : ℂ) (hs' : HD s s' p) (a : ℂ) (ha : HD rep a p)
    (τ : T → ℂ × ℂ) (hτ' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (ZE.cc τ) p) (v : ℂ) :
    del (fun y => KT y (τ y) (jm e y (s y))) p v
      = KT p (τ p) (v • ((a * s p + e * s', 0) : ℂ × ℂ)) := by
  have t1 := HD.conj_hol (fst_hol hτ')
  have t2 := HD.conj_hol (snd_hol hτ')
  have hN : HD (fun y => (nr y : ℂ)) 0 p :=
    (HD.radial (rep_holAt p_mem_V) ha (g := fun t => t) (hasDerivAt_id _)).of_eq
      (by simp [rep_p])
  have hZ2 : HD (fun y => rep y * rep y) 0 p := (ha.mul ha).of_eq (by simp [rep_p])
  have hZs := (ha.mul hs').add ((HD.const e p).mul hs')
  have hZs2 := hZ2.mul ((HD.const e p).mul hs')
  have hc0 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => rep y * rep y) p :=
    (rep_holAt p_mem_V).mul (rep_holAt p_mem_V)
  have hCZ2 := HD.conj_hol hc0
  have hN2 := hN.mul hN
  have hN4 := hN2.mul hN2
  have hA := ((HD.const 1 p).add ((HD.const (-2/3) p).mul hN2)).add ((HD.const (1/5) p).mul hN4)
  have hB := (HD.const (-1/3) p).add ((HD.const (-1/5) p).mul hN2)
  have hDD := (HD.const (4/3) p).add ((HD.const (1/5) p).mul hN2)
  have big := (((((t1.mul hZs).mul hA).add ((t1.mul hZs2).mul (hCZ2.mul hB))).add
    ((t2.mul hZs).mul (hZ2.mul hB))).add ((t2.mul hZs2).mul hDD))
  have big2 := big.congr (g := fun y => KT y (τ y) (jm e y (s y))) (by
    filter_upwards [KT_near] with y hy
    rw [hy τ (fun y => jm e y (s y)), herm_apply]
    have hcc : ZE.cc (fun y => jm e y (s y)) y
        = (rep y * s y + e * s y, rep y * rep y * (e * s y)) := by
      by_cases hyp : y = p
      · subst hyp
        rw [Glue.cc_p, jm_p, rep_p]
        simp
      · rw [ZE_cc_ne _ hyp, jm_ne _ _ hyp]
        refine Prod.ext rfl ?_
        dsimp only; ring
    rw [hcc]
    simp only [map_mul]
    ring)
  rw [big2.del_eq v, KT_p, herm_apply]
  have hnp : nr p = 0 := by simp [nr, rep_p]
  simp only [Glue.cc_p, rep_p, hnp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  simp
  ring

theorem chern_ne {x : T} (h : x ≠ p) (e : ℂ) (s : T → ℂ) (s' : ℂ) (hs' : HD s s' x)
    (r q₁ q₂ A B : ℂ) (h1 : HD RT r x)
    (h2 : HD (fun y => starRingEnd ℂ (rep y) * PT y) q₁ x) (h3 : HD (fun y => rep y * PT y) q₂ x)
    (k1 : A * RT x + B * (starRingEnd ℂ (rep x) * PT x) = r + e * q₁)
    (k2 : A * (rep x * PT x) + B = q₂)
    (τ : T → ℂ × ℂ) (hτ' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω τ x) (v : ℂ) :
    del (fun y => KT y (τ y) (jm e y (s y))) x v
      = KT x (τ x) (v • ((s' + s x * A, s' * e + s x * B) : ℂ × ℂ)) := by
  have t1 := HD.conj_hol (fst_hol hτ')
  have t2 := HD.conj_hol (snd_hol hτ')
  have big := (((((t1.mul hs').mul h1).add ((t1.mul ((HD.const e x).mul hs')).mul h2)).add
    ((t2.mul hs').mul h3)).add ((t2.mul ((HD.const e x).mul hs')).mul (HD.const 1 x)))
  have big2 := big.congr (g := fun y => KT y (τ y) (jm e y (s y))) (by
    filter_upwards [isOpen_compl_singleton.mem_nhds h] with y hy
    rw [jm_ne _ _ hy, KT_ne hy, herm_apply])
  rw [big2.del_eq v, KT_ne h, herm_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  generalize starRingEnd ℂ (τ x).1 = c1
  generalize starRingEnd ℂ (τ x).2 = c2
  linear_combination (-(c1 * v * s x)) * k1 + (-(c2 * v * s x)) * k2

theorem sff (κ : T → ℂ) (h0 : κ p = 0) (hκ : ∀ x, x ≠ p → ∃ r q₁ q₂ : ℂ, HD RT r x ∧
    HD (fun y => starRingEnd ℂ (rep y) * PT y) q₁ x ∧ HD (fun y => rep y * PT y) q₂ x ∧
    r + rep x * PT x * q₁ = starRingEnd ℂ (rep x) * PT x * q₂ ∧
    κ x = (RT x * q₂ - rep x * PT x * r - q₁) / (RT x - nr x * PT x ^ 2))
    (e : ℂ) (he : e * e = 1) :
    IsSecondFundamentalForm (S := SB) (E := ZE.B) (Q := ZQ.B) KM (jB e) (gB e) (bB κ) := by
  intro x U s hU hx hs
  have hs1 := ((SB_sec s).1 hs).contMDiffAt (hU.mem_nhds hx)
  obtain ⟨s', hs'⟩ := HD.hol hs1
  by_cases h : x = p
  · subst h
    obtain ⟨a, ha⟩ := HD.hol (rep_holAt p_mem_V)
    let D : ℂ →ₗ[ℂ] ℂ × ℂ := LinearMap.toSpanSingleton ℂ (ℂ × ℂ) (a * s p + e * s', 0)
    refine ⟨D, ?_, ?_⟩
    · intro W τ hW hpW hτ v
      exact chern_p e s s' hs' a ha τ (((ZE.sec_iff _ hW).1 hτ).2 hpW) v
    · have key : ∀ (v t : ℂ), κ p * v * t = gm e p (D v) := by
        intro v t
        rw [h0, gm_p]
        change _ = e * (v • ((a * s p + e * s', 0) : ℂ × ℂ)).2
        simp
      exact fun v => key v (s p)
  · obtain ⟨r, q₁, q₂, h1, h2, h3, h4, h5⟩ := hκ x h
    have hzz : starRingEnd ℂ (rep x) * rep x = (nr x : ℂ) := zz x
    have hΔ : RT x - (nr x : ℂ) * PT x ^ 2 ≠ 0 := by
      have := (gap_ne h).ne'
      unfold RT PT
      exact_mod_cast this
    generalize hP : PT x = P at *
    generalize hR : RT x = R at *
    generalize hZ : rep x = Z at *
    generalize hn : (nr x : ℂ) = n at *
    obtain ⟨A, hA⟩ : ∃ A, A * (R - n * P ^ 2) = (r + e * q₁) - starRingEnd ℂ Z * P * q₂ :=
      ⟨_, div_mul_cancel₀ _ hΔ⟩
    obtain ⟨B, hB⟩ : ∃ B, B * (R - n * P ^ 2) = R * q₂ - Z * P * (r + e * q₁) :=
      ⟨_, div_mul_cancel₀ _ hΔ⟩
    have k1 : A * R + B * (starRingEnd ℂ Z * P) = r + e * q₁ := by
      apply mul_right_cancel₀ hΔ
      linear_combination R * hA + starRingEnd ℂ Z * P * hB
        + (-(r + e * q₁) * P ^ 2) * hzz
    have k2 : A * (Z * P) + B = q₂ := by
      apply mul_right_cancel₀ hΔ
      linear_combination Z * P * hA + hB + (-(P ^ 2) * q₂) * hzz
    have k3 : κ x = B - e * A := by
      rw [h5, div_eq_iff hΔ]
      linear_combination (-1 : ℂ) * hB + e * hA + q₁ * he + e * h4
    let D : ℂ →ₗ[ℂ] ℂ × ℂ :=
      LinearMap.toSpanSingleton ℂ (ℂ × ℂ) (s' + s x * A, s' * e + s x * B)
    refine ⟨D, ?_, ?_⟩
    · intro W τ hW hxW hτ v
      exact chern_ne h e s s' hs' r q₁ q₂ A B h1 h2 h3 (by rw [hR, hZ, hP]; exact k1)
        (by rw [hZ, hP]; exact k2) τ (((ZE.sec_iff _ hW).1 hτ).1 x hxW h) v
    · have key : ∀ (v t : ℂ), t = s x → κ x * v * t = gm e x (D v) := by
        intro v t ht
        rw [k3, gm_ne _ _ h]
        change _ = (v • ((s' + s x * A, s' * e + s x * B) : ℂ × ℂ)).2
          - e * (v • ((s' + s x * A, s' * e + s x * B) : ℂ × ℂ)).1
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← ht]
        ring
      exact fun v => key v (s x) rfl

end OMA.Work

/-- The map `[j] ↦ [β*]` need not be injective. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412964.main) := by
  intro H
  obtain ⟨κ, h0, hκ⟩ := OMA.Work.kappa_exists
  obtain ⟨c, _, hc⟩ := H OMA.Work.T OMA.Work.not_simplyConnected_T OMA.Work.SB OMA.Work.ZE.B
    OMA.Work.ZQ.B OMA.Work.simple_E OMA.Work.KM (OMA.Work.jB 1) (OMA.Work.jB (-1))
    (OMA.Work.gB 1) (OMA.Work.gB (-1)) (OMA.Work.bB κ) (OMA.Work.bB κ)
    (OMA.Work.ext_B 1 (by ring)) (OMA.Work.ext_B (-1) (by ring))
    (OMA.Work.sff κ h0 hκ 1 (by ring)) (OMA.Work.sff κ h0 hκ (-1) (by ring))
    ⟨1, one_ne_zero, fun x v s => (one_smul ℂ _).symm⟩
  obtain ⟨x, hx⟩ : ∃ x, x ≠ OMA.Work.p := by
    have h1 : (𝓝[≠] OMA.Work.p).NeBot := inferInstance
    exact (h1.nonempty_of_mem self_mem_nhdsWithin)
  have h2 : OMA.Work.jm 1 x 1 = c • OMA.Work.jm (-1) x 1 := hc x (1 : ℂ)
  rw [OMA.Work.jm_ne _ _ hx, OMA.Work.jm_ne _ _ hx] at h2
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg Prod.snd h2
  simp at h3 h4
  rw [← h3] at h4
  norm_num at h4
