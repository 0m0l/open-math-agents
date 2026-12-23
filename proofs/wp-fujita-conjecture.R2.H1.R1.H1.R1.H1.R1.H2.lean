import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1

-- Credit: @francescog91
open OMA.S_wp_fujita_conjecture Filter Function Set
open scoped Manifold ContDiff Topology

-- Chart compatibility argument adapted from @pmaster (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6690072e8e549a75835580ee13f9562c25df7799/proofs/wp-fujita-conjecture.R1.H1.R1.H1.lean
private lemma analytic_change {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (i j p : M) (hi : p ∈ (L.chart i).source)
    (hj : p ∈ (L.chart j).source) :
    AnalyticAt ℂ (L.chart j ∘ (L.chart i).symm) (L.chart i p) := by
  have hc := (IsManifold.compatible_of_mem_maximalAtlas (L.compatible i) (L.compatible j)).1
  have hd : ContDiffOn ℂ ω (L.chart j ∘ (L.chart i).symm)
      ((L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source) := by
    simpa [contDiffPregroupoid, mfld_simps] using hc
  apply ContDiffAt.analyticAt
  apply hd.contDiffAt
  apply ((L.chart i).isOpen_inter_preimage_symm (L.chart j).open_source).mem_nhds
  exact ⟨(L.chart i).map_source hi, show (L.chart i).symm (L.chart i p) ∈ (L.chart j).source by
    rwa [(L.chart i).left_inv hi]⟩

-- Factor the inverse coordinate change in the single centered variable.
private lemma centered_factor (B : Coordinates 1 → Coordinates 1) (y : Coordinates 1)
    (hb : AnalyticAt ℂ B y) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ w : Coordinates 1,
      B w 0 - B y 0 = (w 0 - y 0) * G (w 0 - y 0) := by
  let c : ℂ → Coordinates 1 := fun t _ => t + y 0
  have hc : AnalyticAt ℂ c 0 :=
    AnalyticAt.pi (f := fun _ : Fin 1 => fun t : ℂ => t + y 0)
      (fun _ => analyticAt_id.add analyticAt_const)
  have hc0 : c 0 = y := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [c]
  let F : ℂ → ℂ := fun t => B (c t) 0
  have hf : AnalyticAt ℂ F 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _).comp
      (hb.comp_of_eq hc hc0)
  obtain ⟨G, hg, he⟩ := hf.exists_eq_sum_add_pow_mul 1
  refine ⟨G, hg, fun w => ?_⟩
  have hw : c (w 0 - y 0) = w := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [c]
  have eh : B w 0 = B y 0 + (w 0 - y 0) * G (w 0 - y 0) := by
    simpa [F, hw, hc0, Finset.sum_range_one, smul_eq_mul] using he (w 0 - y 0)
  rw [eh, add_sub_cancel_left]

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro M _ _ _ L m D u hu reg p i hi
  rintro ⟨h, hh, he⟩
  let x := L.chart i p
  let y := L.chart p p
  let A := L.chart p ∘ (L.chart i).symm
  let B := L.chart i ∘ (L.chart p).symm
  let g := L.transition i p ∘ (L.chart i).symm
  have hp := L.mem_source p
  have hx : (L.chart i).symm x ∈ (L.chart p).source := by
    simpa only [x, (L.chart i).left_inv hi] using hp
  have ha : AnalyticAt ℂ A x := analytic_change L i p p hi hp
  have hxy : A x = y := by simp only [A, x, y, comp_apply, (L.chart i).left_inv hi]
  have hyx : B y = x := by simp only [B, x, y, comp_apply, (L.chart p).left_inv hp]
  obtain ⟨G, hG, hfactor⟩ := centered_factor B y (analytic_change L p i p hp hi)
  let t := fun z => A z 0 - y 0
  have ht : AnalyticAt ℂ t x :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _).comp ha).sub
      analyticAt_const
  have hg : AnalyticAt ℂ g x :=
    L.transition_holomorphic i p x ⟨(L.chart i).map_source hi, hx⟩
  refine ⟨fun z => G (t z) ^ D p * g z ^ m * h (A z), ?_, ?_⟩
  · have ht0 : t x = 0 := by simp [t, hxy]
    exact (((hG.comp_of_eq ht ht0).pow _).mul (hg.pow _)).mul (hh.comp_of_eq ha hxy)
  · have ho : ∀ᶠ z in 𝓝 x, z ∈ (L.chart i).target ∧ (L.chart i).symm z ∈ (L.chart p).source :=
      ((L.chart i).isOpen_inter_preimage_symm (L.chart p).open_source).mem_nhds
        ⟨(L.chart i).map_source hi, hx⟩
    have hlim : Tendsto A (𝓝 x) (𝓝 y) := hxy ▸ ha.continuousAt.tendsto
    filter_upwards [ho, hlim.eventually he] with z hz hz'
    intro _ hd
    have hinv : (L.chart p).symm (A z) = (L.chart i).symm z :=
      (L.chart p).left_inv hz.2
    have hBA : B (A z) = z := by
      rw [show B (A z) = L.chart i ((L.chart p).symm (A z)) from rfl, hinv,
        (L.chart i).right_inv hz.1]
    have hf := hfactor (A z)
    rw [hBA, hyx] at hf
    have hr := hz' ((L.chart p).map_source hz.2) (by rwa [hinv])
    have tr := hu i p _ hd ((L.chart i).map_target hz.1) hz.2
    rw [(L.chart i).right_inv hz.1] at tr
    change u p (A z) = (g z ^ m)⁻¹ * u i z at tr
    have gn : g z ≠ 0 := L.transition_ne i p _ ((L.chart i).map_target hz.1) hz.2
    have tr' : g z ^ m * u p (A z) = u i z := by
      rw [tr, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ gn), one_mul]
    change G (t z) ^ D p * g z ^ m * h (A z) = (z 0 - x 0) ^ D p * u i z
    rw [hr, hf, mul_pow, ← tr']
    unfold t y
    ring
