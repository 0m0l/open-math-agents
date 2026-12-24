import OMAReductions.R_wp_fujita_conjecture_R1

-- Reduction wp-fujita-conjecture.R1.H1.R2 of step wp-fujita-conjecture.R1.H1
-- Credit: @kumagi

/-!
# Borderline freeness via a weighted Cousin problem

Use one chart around x and the complement of x. A fractional divisor
supplies a weight which fails local integrability only at x in the chart.
Split the constant overlap coefficient 1 as u + v. The correction u
has finite weighted square integral and hence vanishes at x. The
punctured section v therefore fills in with coefficient 1 at x.

Both the construction of the weight and the weighted splitting theorem
are hypotheses. The determinant and chart calculations, vanishing of
the correction, and extension in all frames are proved below.
-/

namespace OMA.R_wp_fujita_conjecture_R1_H1_R2

open OMA.S_wp_fujita_conjecture Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (L : HolomorphicLineBundle n M)

lemma change_analytic (i j x : M) (hi : x ∈ (L.chart i).source)
    (hj : x ∈ (L.chart j).source) :
    AnalyticAt ℂ (L.chart i ∘ (L.chart j).symm) (L.chart j x) := by
  have h := ModelWithCorners.contDiffWithinAt_extendCoordChange'
    (L.compatible j) (L.compatible i) hj hi
  change ContDiffWithinAt ℂ ω (L.chart i ∘ (L.chart j).symm)
    (Set.range (id : Coordinates n → Coordinates n)) (L.chart j x) at h
  rw [Set.range_id, contDiffWithinAt_univ] at h
  exact h.analyticAt

lemma det_analytic {p : Coordinates n} {F : Coordinates n → Coordinates n →L[ℂ] Coordinates n}
    (h : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (fun z => LinearMap.det (F z).toLinearMap) p := by
  simp_rw [← LinearMap.det_toMatrix', Matrix.det_apply, LinearMap.toMatrix'_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have ha : AnalyticAt ℂ (fun z => ∏ i, F z (Pi.single i 1) (σ i)) p := by
    apply Finset.analyticAt_fun_prod
    intro i _
    let ev : (Coordinates n →L[ℂ] Coordinates n) →L[ℂ] Coordinates n :=
      ContinuousLinearMap.apply ℂ (Coordinates n) (Pi.single i 1)
    let pr : Coordinates n →L[ℂ] ℂ := ContinuousLinearMap.proj (σ i)
    exact ((pr.comp ev).analyticAt _).comp h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using ha
  · simp [hs]
    exact ha.neg

lemma frame_analytic (m : ℕ) (i j x : M) (hi : x ∈ (L.chart i).source)
    (hj : x ∈ (L.chart j).source) :
    AnalyticAt ℂ (adjointTransition L m i j ∘ (L.chart j).symm) (L.chart j x) := by
  have h := change_analytic L i j x hi hj
  have ht := L.transition_holomorphic i j (L.chart i x)
    ⟨(L.chart i).map_source hi, by simpa only [Set.mem_preimage, (L.chart i).left_inv hi] using hj⟩
  have hg : AnalyticAt ℂ (L.transition i j ∘ (L.chart j).symm) (L.chart j x) := by
    have ht' : AnalyticAt ℂ (L.transition i j ∘ (L.chart i).symm)
        ((L.chart i ∘ (L.chart j).symm) (L.chart j x)) := by
      simpa only [Function.comp_apply, (L.chart j).left_inv hj] using ht
    refine (ht'.comp h).congr ?_
    have hs := (L.chart j).continuousAt_symm ((L.chart j).map_source hj)
    filter_upwards [hs.preimage_mem_nhds ((L.chart i).open_source.mem_nhds
      (by rwa [(L.chart j).left_inv hj]))] with z hz
    simp only [Function.comp_apply, (L.chart i).left_inv (show (L.chart j).symm z ∈ _ from hz)]
  refine ((det_analytic h.fderiv).mul (hg.pow m)).congr ?_
  filter_upwards [(L.chart j).open_target.mem_nhds ((L.chart j).map_source hj)] with z hz
  simp [adjointTransition, (L.chart j).right_inv hz]

lemma frame_diag (m : ℕ) (x : M) : adjointTransition L m x x x = 1 := by
  have hx := L.mem_source x
  have h : (L.chart x ∘ (L.chart x).symm) =ᶠ[𝓝 (L.chart x x)] id := by
    filter_upwards [(L.chart x).open_target.mem_nhds ((L.chart x).map_source hx)] with z hz
    exact (L.chart x).right_inv hz
  have ht : L.transition x x x = 1 :=
    (mul_eq_left₀ (L.transition_ne x x x hx hx)).mp (L.transition_comp x x x x hx hx hx)
  unfold adjointTransition
  rw [h.fderiv_eq, fderiv_id, ht, one_pow, mul_one]
  exact LinearMap.det_id

lemma frame_comp (m : ℕ) (i j k x : M) (hi : x ∈ (L.chart i).source)
    (hj : x ∈ (L.chart j).source) (hk : x ∈ (L.chart k).source) :
    adjointTransition L m j k x * adjointTransition L m i j x =
      adjointTransition L m i k x := by
  have he : (L.chart i ∘ (L.chart k).symm) =ᶠ[𝓝 (L.chart k x)]
      (L.chart i ∘ (L.chart j).symm) ∘ (L.chart j ∘ (L.chart k).symm) := by
    have hs := (L.chart k).continuousAt_symm ((L.chart k).map_source hk)
    filter_upwards [hs.preimage_mem_nhds ((L.chart j).open_source.mem_nhds
      (by rwa [(L.chart k).left_inv hk]))] with z hz
    simp only [Function.comp_apply, (L.chart j).left_inv (show (L.chart k).symm z ∈ _ from hz)]
  have hd := (change_analytic L i j x hi hj).differentiableAt
  have hd' : DifferentiableAt ℂ (L.chart i ∘ (L.chart j).symm)
      ((L.chart j ∘ (L.chart k).symm) (L.chart k x)) := by
    simpa only [Function.comp_apply, (L.chart k).left_inv hk] using hd
  unfold adjointTransition
  rw [he.fderiv_eq, fderiv_comp _ hd' (change_analytic L j k x hj hk).differentiableAt,
    Function.comp_apply, (L.chart k).left_inv hk, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, ← L.transition_comp i j k x hi hj hk, mul_pow]
  ring


/-- If the weight has infinite mass on every neighborhood, a continuous
coefficient with finite weighted square integral must vanish at the center. -/
lemma vanishes {p : Coordinates n} {u : Coordinates n → ℂ} {W : Coordinates n → ℝ}
    (hu : ContinuousAt u p)
    (hw : ∀ V ∈ 𝓝 p, ¬ HasFiniteIntegral W (volume.restrict V))
    (hint : ∃ V ∈ 𝓝 p, HasFiniteIntegral (fun z => ‖u z‖^2 * W z) (volume.restrict V)) :
    u p = 0 := by
  by_contra hn
  obtain ⟨V,hV,hfin⟩ := hint
  let b := ‖u p‖^2 / 2
  have hb : 0 < b := by unfold b; positivity
  have he : ∀ᶠ z in 𝓝 p, b < ‖u z‖^2 :=
    (hu.norm.pow 2).eventually (lt_mem_nhds (by change b < ‖u p‖^2; unfold b at *; linarith))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hV he)
  have hf := hfin.mono_measure (Measure.restrict_mono_set volume
    (show Metric.ball p r ⊆ V from fun z hz => (hr' hz).1))
  apply hw _ (Metric.ball_mem_nhds p hr)
  apply (hf.const_mul b⁻¹).mono
  refine ae_restrict_of_forall_mem measurableSet_ball ?_
  intro z hz
  have hle : b ≤ ‖u z‖^2 := le_of_lt (hr' hz).2
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb),
    abs_of_nonneg (sq_nonneg ‖u z‖)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv_mul₀ hb).mpr hle)

/-- Extend a compatible family on the complement of x whenever its
coefficient in frame x agrees on a punctured neighborhood with an
analytic germ a. Every other frame is filled by the Jacobian rule. -/
lemma glue [T2Space M] (m : ℕ) (x : M) (a : Coordinates n → ℂ)
    (ha : AnalyticAt ℂ a (L.chart x x)) (v : M → Coordinates n → ℂ)
    (hv : ∀ i y, y ≠ x → y ∈ (L.chart i).source → AnalyticAt ℂ (v i) (L.chart i y))
    (hc : ∀ i j y, y ≠ x → y ∈ (L.chart i).source → y ∈ (L.chart j).source →
      v j (L.chart j y) = adjointTransition L m i j y * v i (L.chart i y))
    (he : ∀ᶠ z in 𝓝 (L.chart x x), z ≠ L.chart x x → v x z = a z) :
    ∃ s : GlobalSection L (adjointTransition L m), s.val x (L.chart x x) = a (L.chart x x) := by
  classical
  let s := fun i z => if (L.chart i).symm z = x then
    adjointTransition L m x i x * a (L.chart x x) else v i z
  have hx := L.mem_source x
  refine ⟨⟨s, ?_, ?_⟩, ?_⟩
  · intro i z hz
    let y := (L.chart i).symm z
    have hi : y ∈ (L.chart i).source := (L.chart i).map_target hz
    have hy : L.chart i y = z := (L.chart i).right_inv hz
    by_cases h : y = x
    · rw [h] at hi hy
      rw [← hy]
      have hchg := change_analytic L x i x hx hi
      have hcomp : AnalyticAt ℂ a ((L.chart x ∘ (L.chart i).symm) (L.chart i x)) := by
        simpa only [Function.comp_apply, (L.chart i).left_inv hi] using ha
      refine ((frame_analytic L m x i x hx hi).mul (hcomp.comp hchg)).congr ?_
      have hs := (L.chart i).continuousAt_symm ((L.chart i).map_source hi)
      have ht : Tendsto (L.chart x ∘ (L.chart i).symm) (𝓝 (L.chart i x))
          (𝓝 (L.chart x x)) := by
        simpa only [ContinuousAt, Function.comp_apply, (L.chart i).left_inv hi] using
          hchg.continuousAt
      filter_upwards [(L.chart i).open_target.mem_nhds ((L.chart i).map_source hi),
        hs.preimage_mem_nhds ((L.chart x).open_source.mem_nhds
          (by rw [(L.chart i).left_inv hi]; exact hx)), ht.eventually he] with t hit hxt hval
      have hx' : (L.chart i).symm t ∈ (L.chart x).source := hxt
      by_cases ht' : (L.chart i).symm t = x
      · simp [s, ht']
      have hne : L.chart x ((L.chart i).symm t) ≠ L.chart x x :=
        fun hh => ht' ((L.chart x).injOn hx' hx hh)
      have eq := hc x i _ ht' hx' ((L.chart i).map_target hit)
      simp only [Function.comp_apply] at hval
      rw [(L.chart i).right_inv hit, hval hne] at eq
      simpa only [Pi.mul_apply, Function.comp_apply, s, if_neg ht'] using eq.symm
    · have hvi := hv i y h hi
      rw [hy] at hvi
      refine hvi.congr ?_
      filter_upwards [((L.chart i).continuousAt_symm hz).eventually_ne h] with t ht
      simp [s,ht]
  · intro i j y hi hj
    by_cases h : y = x
    · subst y
      simp only [s, (L.chart i).left_inv hi, (L.chart j).left_inv hj, if_true,
        ← mul_assoc, frame_comp L m x i j x hx hi hj]
    · simpa [s, (L.chart i).left_inv hi, (L.chart j).left_inv hj, h] using hc i j y h hi hj
  · simp [s, (L.chart x).left_inv hx, frame_diag]


/-- Isolation problem. A fractional divisor of cost strictly below n+1
should have an isolated failure of local integrability at the chosen point.
The weight need only be integrable locally off the center in a single chart. -/
def H1 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L → ∀ x : M,
    ∃ (k : ℕ) (c : ℝ) (σ : GlobalSection L (fun i j y => L.transition i j y ^ k)),
      0 < k ∧ 0 < c ∧ c * k < (n : ℝ) + 1 ∧
      let p := L.chart x x
      let W := fun z => ‖σ.val x z‖ ^ (-2 * c)
      (∀ V ∈ 𝓝 p, ¬ HasFiniteIntegral W (volume.restrict V)) ∧
      ∃ U : Set (Coordinates n), IsOpen U ∧ p ∈ U ∧ U ⊆ (L.chart x).target ∧
        ∀ z ∈ U, z ≠ p → ∃ V ∈ 𝓝 z, HasFiniteIntegral W (volume.restrict V)

/-- Weighted additive Cousin problem for a punctured chart and the complement
of x. Here m is arbitrary, and the only numerical condition is positive
remaining curvature. This is the vanishing input for the multiplier ideal. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L → ∀ x : M,
    ∀ (m k : ℕ) (c : ℝ) (σ : GlobalSection L (fun i j y => L.transition i j y ^ k)),
      0 < k → 0 < c → c * k < (m : ℝ) →
      let p := L.chart x x
      let W := fun z => ‖σ.val x z‖ ^ (-2 * c)
      ∀ U : Set (Coordinates n), IsOpen U → p ∈ U → U ⊆ (L.chart x).target →
      ∀ h : Coordinates n → ℂ, AnalyticOnNhd ℂ h (U \ {p}) →
      (∀ z ∈ U, z ≠ p → ∃ V ∈ 𝓝 z,
        HasFiniteIntegral (fun t => ‖h t‖^2 * W t) (volume.restrict V)) →
      ∃ (u : Coordinates n → ℂ) (v : M → Coordinates n → ℂ),
        AnalyticOnNhd ℂ u U ∧
        (∃ V ∈ 𝓝 p, HasFiniteIntegral (fun t => ‖u t‖^2 * W t) (volume.restrict V)) ∧
        (∀ i y, y ≠ x → y ∈ (L.chart i).source → AnalyticAt ℂ (v i) (L.chart i y)) ∧
        (∀ i j y, y ≠ x → y ∈ (L.chart i).source → y ∈ (L.chart j).source →
          v j (L.chart j y) = adjointTransition L m i j y * v i (L.chart i y)) ∧
        ∀ z ∈ U, z ≠ p → h z = u z + v x z

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R1.H1 := by
  intro isolate split n hn M _ _ _ _ _ L hL x
  obtain ⟨k,c,σ,hk,hc,hcost,hw,U,ho,hp,ht,hpunct⟩ := isolate n hn M L hL x
  have hcost' : c * k < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcost
  obtain ⟨u,v,hu,hfin,hv,hgl,hadd⟩ :=
    split n hn M L hL x (n+1) k c σ hk hc hcost' U ho hp ht (fun _ => 1)
      analyticOnNhd_const (by simpa using hpunct)
  have hzero := vanishes (hu _ hp).continuousAt hw hfin
  have he : ∀ᶠ z in 𝓝 (L.chart x x), z ≠ L.chart x x → v x z = 1 - u z := by
    filter_upwards [ho.mem_nhds hp] with z hz hne
    rw [hadd z hz hne, add_sub_cancel_left]
  obtain ⟨s,hs⟩ := glue L (n+1) x (fun z => 1 - u z)
    (analyticAt_const.sub (hu _ hp)) v hv hgl he
  exact ⟨s, by rw [hs, hzero, sub_zero]; exact one_ne_zero⟩

end OMA.R_wp_fujita_conjecture_R1_H1_R2
