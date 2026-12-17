import OMAStatements.S_mo_210067

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_210067

noncomputable section

universe u v

private def sectionIm (y : ℝ) : ℂ := (y : ℂ) * Complex.I

@[simp] private theorem im_sectionIm (y : ℝ) : (sectionIm y).im = y := by
  simp [sectionIm, Complex.mul_im]

private theorem horizontal_invariance {Y : Type v} [TopologicalSpace Y] [T2Space Y]
    {f : ℂ → Y} (hf : Continuous f) (hq : Equalizes f) (r : ℝ) (z : ℂ) :
    f (translate r z) = f z := by
  let periods : AddSubgroup ℝ :=
    { carrier := {a | ∀ w, f (translate a w) = f w}
      zero_mem' := by simp [translate]
      add_mem' := by
        intro a b ha hb w
        calc
          f (translate (a + b) w) = f (translate b (translate a w)) := by
            simp [translate, add_assoc]
          _ = f (translate a w) := hb _
          _ = f w := ha _
      neg_mem' := by
        intro a ha w
        have h := ha (translate (-a) w)
        simpa [translate, add_assoc] using h.symm }
  have hle : AddSubgroup.closure ({Real.sqrt 2, 1} : Set ℝ) ≤ periods := by
    apply (AddSubgroup.closure_le periods).mpr
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact fun w => (hq w).2
    · exact fun w => (hq w).1
  have hdense : Dense (↑(AddSubgroup.closure ({Real.sqrt 2, 1} : Set ℝ)) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have hclosed : IsClosed {a : ℝ | f (translate a z) = f z} :=
    isClosed_eq (hf.comp (by unfold translate; fun_prop)) continuous_const
  exact closure_minimal (fun a ha => hle ha z) hclosed (hdense r)

private theorem const_horizontal_deriv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℝ → E) (z : ℂ) : deriv (v ∘ Complex.im) z = 0 := by
  let a : ℝ → ℂ := fun t => z + (t : ℂ)
  have ha : Continuous a := by
    dsimp [a]
    fun_prop
  have ht : Tendsto a (𝓝[({0} : Set ℝ)ᶜ] 0) (𝓝[({z} : Set ℂ)ᶜ] z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (ha.continuousAt (x := (0 : ℝ))).tendsto
      simpa [a] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [a] using ht
  apply deriv_zero_of_frequently_const (c := v z.im)
  intro he
  obtain ⟨t, hv⟩ := (ht.eventually he).exists
  exact hv (by simp [a])

private theorem no_complex_cocone (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold (𝓘(ℂ, E)) 1 Y]
    (e : ℝ ≃ₜ Y) : ¬ ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, E)) 1 (e ∘ Complex.im) := by
  intro h
  let φ := extChartAt (𝓘(ℂ, E)) (e 0)
  let q : ℂ → Y := e ∘ Complex.im
  let U := q ⁻¹' φ.source
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓘(ℂ, E)) (e 0)).preimage h.continuous
  have h0 : (0 : ℂ) ∈ U := by
    simpa [U, q, φ] using mem_extChartAt_source (𝓘(ℂ, E)) (e 0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let V := Metric.ball (0 : ℂ) r
  have hdiff : DifferentiableOn ℂ (φ ∘ q) V := by
    intro z hz
    have hm : q z ∈ (chartAt E (e 0)).source := by
      rw [← extChartAt_source (𝓘(ℂ, E))]
      exact hball hz
    have hh : ContMDiffAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) 1 φ (q z) :=
      contMDiffAt_extChartAt' hm
    exact ((hh.comp z h.contMDiffAt).contDiffAt.differentiableAt (by simp)).differentiableWithinAt
  have hdz : V.EqOn (deriv (φ ∘ q)) 0 := fun z _ =>
    const_horizontal_deriv (φ ∘ e) z
  let w := sectionIm (r / 2)
  have hw : w ∈ V := by
    have hr2 : r / 2 < r := by linarith
    simpa [w, V, sectionIm, Metric.mem_ball, dist_zero_right, norm_mul,
      Real.norm_of_nonneg (show 0 ≤ r / 2 by positivity), abs_of_pos hr] using hr2
  have hv0 : (0 : ℂ) ∈ V := Metric.mem_ball_self hr
  have hsame : φ (q w) = φ (q 0) :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      hdiff hdz hw hv0
  have heq : q w = q 0 := φ.injOn (hball hw) h0 hsame
  have hreal : r / 2 = 0 := by simpa [q, w] using e.injective heq
  linarith

private theorem factors_smoothly (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Type v) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] (f : ℂ → Y)
    (hf : ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, E)) ∞ f) (hq : Equalizes f) :
    ∃! g : ℝ → Y, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ g ∧ f = g ∘ Complex.im := by
  refine ⟨f ∘ sectionIm, ⟨?_, ?_⟩, ?_⟩
  · apply hf.comp
    apply ContDiff.contMDiff
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  · funext z
    have eq : translate z.re (sectionIm z.im) = z := by
      apply Complex.ext <;> simp [translate, sectionIm, Complex.mul_re, Complex.mul_im]
    change f z = f (sectionIm z.im)
    simpa only [eq] using horizontal_invariance hf.continuous hq z.re (sectionIm z.im)
  · rintro g ⟨_, hg⟩
    funext y
    have hy := congrFun hg (sectionIm y)
    simpa [Function.comp_def] using hy.symm

end

end OMA.S_mo_210067

open OMA.S_mo_210067

theorem OMA.solution : type_of% @OMA.S_mo_210067.main := by
  refine ⟨?_, Complex.imCLM.contDiff.contMDiff, ?_, factors_smoothly, no_complex_cocone⟩
  · intro r
    apply ContDiff.contMDiff
    unfold OMA.S_mo_210067.translate
    fun_prop
  · intro z
    simp [OMA.S_mo_210067.translate]
