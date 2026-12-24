import OMAStatements.S_mo_150004

/-!
Credit: @bigdegenenergy.

The compact test's generator only needs to be nonpositive up to the exit.
The exit sequence is fixed as a function of the paths, allowing passage from
small sample spaces to arbitrary sample spaces by taking an image law.
-/

namespace OMA.R_mo_150004_R1

open MeasureTheory
open scoped NNReal Topology
open OMA.S_mo_150004 (generator IsDiffusion IsViscositySupersolution IsLocalSupermartingale)

/-- Compact-test sign-of-drift lemma, also usable after optional sampling.
For the ordinary compactly supported case take `τ = ⊤`. -/
def H1 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 m) (b σ φ : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0),
    Continuous b → Continuous σ → ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) →
    Adapted F (stoppedProcess X τ) →
    Martingale (stoppedProcess (fun t ω => φ (X t ω) - φ x₀ -
      ∫ s in (0 : ℝ)..(t : ℝ), generator b σ φ (X s.toNNReal ω)) τ) F μ →
    (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → generator b σ φ (X t ω) ≤ 0) →
    Supermartingale (stoppedProcess (fun t ω => φ (X t ω)) τ) F μ

/-- Localize the compensated compact-test martingales. The cutoff is one on
an open neighborhood of the entire closed interval used in stopping. -/
def H2 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous],
    (∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) →
    ∀ (b σ v : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ),
    (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K σ) →
    IsDiffusion μ F b σ x₀ X → ContDiff ℝ 2 v → (∀ x, generator b σ v x ≤ 0) →
    let τ := fun n : ℕ => hittingAfter X {x | (n : ℝ) + 1 ≤ |x - x₀|} 0
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      Adapted F (stoppedProcess X (τ n)) ∧
      Martingale (stoppedProcess (fun t ω => φ (X t ω) - φ x₀ -
        ∫ s in (0 : ℝ)..(t : ℝ), generator b σ φ (X s.toNNReal ω)) (τ n)) F μ ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → generator b σ φ (X t ω) ≤ 0) ∧
      (∀ t : ℝ≥0, stoppedProcess (fun i ω => φ (X i ω)) (τ n) t =ᵐ[μ]
        stoppedProcess (fun i ω => v (X i ω)) (τ n) t)

/-- The nonsmooth viscosity case, including possible degeneracy, tested on
exits from compact intervals on small sample spaces. -/
def H3 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous],
    (∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) →
    ∀ (b σ v : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ),
    (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K σ) →
    IsDiffusion μ F b σ x₀ X → IsViscositySupersolution b σ v → ¬ContDiff ℝ 2 v →
    let τ := fun n : ℕ => hittingAfter X {x | (n : ℝ) + 1 ≤ |x - x₀|} 0
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Supermartingale (stoppedProcess (fun t ω => v (X t ω)) (τ n)) F μ

lemma small_space (h1 : H1) (h2 : H2) (h3 : H3) {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m) [F.IsRightContinuous]
    (hc : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (b σ v : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (hX : IsDiffusion μ F b σ x₀ X) (hv : IsViscositySupersolution b σ v) :
    let τ := fun n : ℕ => hittingAfter X {x | (n : ℝ) + 1 ≤ |x - x₀|} 0
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Supermartingale (stoppedProcess (fun t ω => v (X t ω)) (τ n)) F μ := by
  by_cases hsmooth : ContDiff ℝ 2 v
  · have hgen : ∀ x, generator b σ v x ≤ 0 := by
      intro x
      apply hv.2 x v hsmooth rfl
      apply Filter.Eventually.of_forall
      intro y
      simp
    obtain ⟨hstop, hexhaust, htests⟩ := h2 μ F hc b σ v x₀ X hb hσ hX hsmooth hgen
    obtain ⟨Kb, hKb⟩ := hb
    obtain ⟨Kσ, hKσ⟩ := hσ
    refine ⟨hstop, hexhaust, fun n => ?_⟩
    obtain ⟨φ, hφ, hcompact, hadapted, hmart, hsign, heq⟩ := htests n
    have hsuper := h1 μ F b σ φ x₀ X _ hKb.continuous hKσ.continuous hφ hcompact
      (hX.2.1.mono (fun _ h => h.2)) hadapted hmart hsign
    refine hsuper.congr (fun t => ?_) heq
    exact (hsmooth.continuous.measurable.comp (hadapted t)).stronglyMeasurable
  · exact h3 μ F hc b σ v x₀ X hb hσ hX hv hsmooth

/-- The image filtration is defined by measurability of inverse images. This
allows us to carry one test event along in addition to the path. -/
lemma image_diffusion {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m)
    (hc : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (b σ : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) (hX : IsDiffusion μ F b σ x₀ X)
    {S : Type} (f : Ω → S) (Z : ℝ≥0 → S → ℝ) (hfZ : ∀ t ω, Z t (f ω) = X t ω) :
    letI mS := m.map f
    let G : Filtration ℝ≥0 mS := ⟨fun t => (F t).map f,
      fun _ _ h => MeasurableSpace.map_mono (F.mono h),
      fun t => MeasurableSpace.map_mono (F.le t)⟩
    IsDiffusion (μ.map f) G b σ x₀ Z := by
  intro G
  letI mS := m.map f
  have hfm : Measurable[m, mS] f := Measurable.of_le_map le_rfl
  letI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hfm.aemeasurable
  have hadapt : Adapted G Z := by
    intro t s hs
    change MeasurableSet[F t] (f ⁻¹' (Z t ⁻¹' s))
    convert hX.1 t hs using 1
    ext ω
    simp [hfZ]
  refine ⟨hadapt, ?_, fun φ hφ hcs => ?_⟩
  · have hp : ∀ᵐ ω ∂μ, Z 0 (f ω) = x₀ ∧ Continuous (fun t => Z t (f ω)) := by
      simpa only [hfZ] using hX.2.1
    apply (ae_map_iff hfm.aemeasurable ?_).2 hp
    change MeasurableSet[m] (f ⁻¹' {z | Z 0 z = x₀ ∧ Continuous (fun t => Z t z)})
    apply MeasurableSet.of_compl
    exact F.le 0 _ (hc _ (ae_iff.mp hp))
  · let M : ℝ≥0 → S → ℝ := fun t z => φ (Z t z) - φ x₀ -
        ∫ r in (0 : ℝ)..(t : ℝ), generator b σ φ (Z r.toNNReal z)
    have hM := hX.2.2 φ hφ hcs
    have hMeq : ∀ t ω, M t (f ω) = φ (X t ω) - φ x₀ -
        ∫ r in (0 : ℝ)..(t : ℝ), generator b σ φ (X r.toNNReal ω) := by
      intro t ω
      simp only [M, hfZ]
    have hm : StronglyAdapted G M := by
      intro t
      apply Measurable.stronglyMeasurable
      intro s hs
      change MeasurableSet[F t] (f ⁻¹' (M t ⁻¹' s))
      convert (hM.stronglyAdapted t).measurable hs using 1
      ext ω
      simp [hMeq]
    have hi : ∀ t, Integrable (M t) (μ.map f) := by
      intro t
      apply (integrable_map_measure ((hm t).mono (G.le t)).aestronglyMeasurable
        hfm.aemeasurable).2
      simpa only [Function.comp_def, hMeq] using hM.integrable t
    change Martingale M G (μ.map f)
    refine ⟨hm, fun i j hij => ?_⟩
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (G.le i) (hi j)
      (fun s _ _ => (hi i).integrableOn) (fun s hs _ => ?_) (hm i).aestronglyMeasurable
    have hsm : MeasurableSet[mS] s := G.le i s hs
    have hsF : MeasurableSet[F i] (f ⁻¹' s) := hs
    rw [setIntegral_map hsm (hi i).1 hfm.aemeasurable,
      setIntegral_map hsm (hi j).1 hfm.aemeasurable]
    simpa only [Function.comp_apply, hMeq] using hM.setIntegral_eq hij hsF

lemma super_of_sets {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m) (Y : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted F Y) (hi : ∀ t, Integrable (Y t) μ)
    (hh : ∀ i j, i ≤ j → ∀ s, MeasurableSet[F i] s → ∫ ω in s, Y j ω ∂μ ≤ ∫ ω in s, Y i ω ∂μ) :
    Supermartingale Y F μ := by
  have hn : Submartingale (-Y) F μ := by
    refine submartingale_of_setIntegral_le ha.neg (fun t => (hi t).neg) ?_
    intro i j hij s hs
    simpa only [Pi.neg_apply, integral_neg] using neg_le_neg (hh i j hij s hs)
  simpa only [neg_neg] using hn.neg

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_150004.main := by
  intro h1 h2 h3 Ω m μ hμ F hF hc b σ v x₀ X hb hσ hX hv
  classical
  let τ := fun n : ℕ => hittingAfter X {x | (n : ℝ) + 1 ≤ |x - x₀|} 0
  -- Include one event in the path code. Its pullback is the event on which
  -- we need the supermartingale inequality.
  have test (a : Set Ω) :
      (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
        ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
      ∀ n, StronglyAdapted F (stoppedProcess (fun t ω => v (X t ω)) (τ n)) ∧
        (∀ t, Integrable (stoppedProcess (fun t ω => v (X t ω)) (τ n) t) μ) ∧
        ∀ i j : ℝ≥0, i ≤ j → MeasurableSet[F i] a →
          ∫ ω in a, stoppedProcess (fun t ω => v (X t ω)) (τ n) j ω ∂μ ≤
          ∫ ω in a, stoppedProcess (fun t ω => v (X t ω)) (τ n) i ω ∂μ := by
    let S := (ℝ≥0 → ℝ) × Bool
    let f : Ω → S := fun ω => (fun t => X t ω, decide (ω ∈ a))
    let Z : ℝ≥0 → S → ℝ := fun t z => z.1 t
    letI mS := m.map f
    let G : Filtration ℝ≥0 mS := ⟨fun t => (F t).map f,
      fun _ _ h => MeasurableSpace.map_mono (F.mono h),
      fun t => MeasurableSpace.map_mono (F.le t)⟩
    have hfm : Measurable[m, mS] f := Measurable.of_le_map le_rfl
    letI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hfm.aemeasurable
    haveI : G.IsRightContinuous := by
      constructor
      intro i
      rw [Filtration.rightCont_eq G]
      change (⨅ j : ℝ≥0, ⨅ _ : j > i, (F j).map f) ≤ (F i).map f
      simp only [← MeasurableSpace.map_iInf]
      rw [← Filtration.rightCont_eq F, Filtration.IsRightContinuous.eq (𝓕 := F)]
    have hcS : ∀ s : Set S, μ.map f s = 0 → MeasurableSet[G 0] s := by
      intro s hs
      exact hc _ (Measure.preimage_null_of_map_null hfm.aemeasurable hs)
    have hZ : IsDiffusion (μ.map f) G b σ x₀ Z :=
      image_diffusion μ F hc b σ x₀ X hX f Z (fun _ _ => rfl)
    let ρ := fun n : ℕ => hittingAfter Z {x | (n : ℝ) + 1 ≤ |x - x₀|} 0
    have hρ (n : ℕ) (ω : Ω) : ρ n (f ω) = τ n ω := by
      simp [ρ, τ, hittingAfter_def, Z, f]
    obtain ⟨hstop, hexh, hsup⟩ := small_space h1 h2 h3 (μ.map f) G hcS b σ v x₀ Z hb hσ hZ hv
    refine ⟨fun n t => ?_, ?_, fun n => ?_⟩
    · have ht := hstop n t
      change MeasurableSet[F t] (f ⁻¹' {z | ρ n z ≤ (t : WithTop ℝ≥0)}) at ht
      simpa only [Set.preimage_ofPred_eq, hρ] using ht
    · have he : ∀ᵐ ω ∂μ, Monotone (fun n => ρ n (f ω)) ∧
          ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ ρ n (f ω) :=
        ae_of_ae_map hfm.aemeasurable hexh
      simpa only [hρ] using he
    · let Y := stoppedProcess (fun t z => v (Z t z)) (ρ n)
      have hY : ∀ t ω, Y t (f ω) = stoppedProcess (fun t ω => v (X t ω)) (τ n) t ω := by
        intro t ω
        simp only [Y, stoppedProcess, hρ, Z, f]
      have hs : Supermartingale Y G (μ.map f) := hsup n
      have hint (t) : Integrable (Y t ∘ f) μ :=
        (integrable_map_measure (hs.integrable t).1 hfm.aemeasurable).1 (hs.integrable t)
      refine ⟨fun t => ?_, fun t => ?_, fun i j hij ha => ?_⟩
      · apply Measurable.stronglyMeasurable
        intro s hsm
        have hpre := (hs.stronglyAdapted t).measurable hsm
        change MeasurableSet[F t] (f ⁻¹' (Y t ⁻¹' s)) at hpre
        simpa only [Set.preimage_preimage, Function.comp_def, hY] using hpre
      · simpa only [Function.comp_def, hY] using hint t
      · let A : Set S := {z | z.2 = true}
        have hA : f ⁻¹' A = a := by ext ω; simp [A, f]
        have hAG : MeasurableSet[G i] A := by change MeasurableSet[F i] (f ⁻¹' A); rwa [hA]
        have hh := hs.setIntegral_le hij hAG
        rw [setIntegral_map (G.le i A hAG) (hs.integrable j).1 hfm.aemeasurable,
          setIntegral_map (G.le i A hAG) (hs.integrable i).1 hfm.aemeasurable, hA] at hh
        simpa only [Function.comp_def, hY] using hh
  obtain ⟨hstop, hexh, hd⟩ := test ∅
  refine ⟨τ, hstop, hexh, fun n => super_of_sets μ F _ (hd n).1 (hd n).2.1 ?_⟩
  exact fun i j hij a ha => ((test a).2.2 n).2.2 i j hij ha

end OMA.R_mo_150004_R1
