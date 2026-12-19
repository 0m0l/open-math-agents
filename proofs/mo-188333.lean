import OMAStatements.S_mo_188333

open MeasureTheory Set
open scoped Topology

/-! The source answer by Joonas Ilmavirta treats an odd-function obstruction
for circular level sets and a positive example via the Radon transform.
https://mathoverflow.net/a/188357
The two arguments here establish the localization criterion and vertical-line
counterexample in the formal statement. -/

theorem OMA.solution : type_of% @OMA.S_mo_188333.main := by
  constructor
  · intro n μ hprob hloc p q hp hp' hq hq' heq
    let E := EuclideanSpace ℝ (Fin n)
    have bound (f g : E → ℝ) (hf : Continuous f) (hf' : HasCompactSupport f)
        (hg : Continuous g) (hg' : HasCompactSupport g)
        (hEq : ∀ t, (∫ y, f y ∂μ t) = ∫ y, g y ∂μ t) : f ≤ g := by
      intro x
      by_contra! hx
      let a : ℝ := (f x - g x) / 2
      have ha : 0 < a := by
        dsimp [a]
        linarith
      have hx' : x ∈ {y : E | a < f y - g y} := by
        change a < f x - g x
        dsimp [a]
        linarith
      have hopen : IsOpen {y : E | a < f y - g y} :=
        isOpen_lt continuous_const (hf.sub hg)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hx')
      obtain ⟨t, ht⟩ := hloc x r hr
      let _ : IsProbabilityMeasure (μ t) := hprob t
      have hfx : Integrable f (μ t) := hf.integrable_of_hasCompactSupport hf'
      have hgx : Integrable g (μ t) := hg.integrable_of_hasCompactSupport hg'
      have hae : ∀ᵐ y ∂μ t, a ≤ f y - g y := ht.mono fun y hy => (hball hy).le
      have hle : (∫ _ : E, a ∂μ t) ≤ ∫ y, (f y - g y) ∂μ t :=
        integral_mono_ae (integrable_const a) (hfx.sub hgx) hae
      have hconst : (∫ _ : E, a ∂μ t) = a := by rw [integral_const, probReal_univ, one_smul]
      rw [hconst, integral_sub hfx hgx, hEq t, sub_self] at hle
      exact (not_lt_of_ge hle) ha
    exact le_antisymm (bound p q hp hp' hq hq' heq)
      (bound q p hq hq' hp hp' (fun t => (heq t).symm))
  · let b (x : ℝ) := max 0 (1 - |x|)
    let g (x : ℝ) := x * b x
    have hbc : Continuous b := continuous_const.max (continuous_const.sub continuous_abs)
    have hgc : Continuous g := continuous_id.mul hbc
    have hbzero {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : b x = 0 := by
      have h : 1 ≤ |x| := by
        by_contra! h
        exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
      exact max_eq_left (sub_nonpos.mpr h)
    have hgzero {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : g x = 0 := by simp [g, hbzero hx]
    have hgcompact : HasCompactSupport g :=
      HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc (fun _ => hgzero)
    have hgint : Integrable g := hgc.integrable_of_hasCompactSupport hgcompact
    have hgodd (x : ℝ) : g (-x) = -g x := by simp [g, b]
    have hsymm : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding g
    simp_rw [hgodd, integral_neg] at hsymm
    have hgintZero : (∫ x : ℝ, g x) = 0 := by linarith
    let p (x : ℝ × ℝ) := b x.1 * g x.2
    refine ⟨p, (hbc.comp continuous_fst).mul (hgc.comp continuous_snd), ?_, ?_, ?_⟩
    · apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (isCompact_Icc.prod isCompact_Icc)
      intro x hx
      by_cases h : x.1 ∈ Icc (-1 : ℝ) 1
      · have h' : x.2 ∉ Icc (-1 : ℝ) 1 := fun h' => hx ⟨h, h'⟩
        simp [p, hgzero h']
      · simp [p, hbzero h]
    · intro h
      have hp := congrFun h (0, (1 : ℝ) / 2)
      norm_num [p, b, g] at hp
    · intro t
      refine ⟨hgint.const_mul (b t), ?_⟩
      change (∫ s : ℝ, b t * g s) = 0
      rw [integral_const_mul, hgintZero, mul_zero]
