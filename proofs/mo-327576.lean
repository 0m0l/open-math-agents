import OMAStatements.S_mo_327576
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_327576

private theorem gaussianSquareIntegrable (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

private theorem centeredGaussianMoment (v : ℝ≥0) :
    IsProbabilityWithSecondMoment (gaussianReal 0 v) := by
  refine ⟨inferInstance, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using gaussianSquareIntegrable v

private theorem graphCostLowerBound {ρ μ : Measure ℝ} {T : ℝ → ℝ}
    (hρ : Integrable (fun x : ℝ => x ^ 2) ρ)
    (hμ : Integrable (fun y : ℝ => y ^ 2) μ)
    (hT : Measurable T) (hmap : ρ.map T = μ) (hhalf : ∀ x, T x = x / 2) :
    (∫ x, ‖x - T x‖ ^ 2 ∂ρ) ≤ wassersteinSquared ρ μ := by
  let f : ℝ → ℝ := fun x => x ^ 2 / 2
  let g : ℝ → ℝ := fun y => -(y ^ 2)
  have hf : Integrable f ρ := hρ.div_const 2
  have hg : Integrable g μ := hμ.neg
  have hgT : Integrable g (ρ.map T) := by rwa [hmap]
  have hgComp : Integrable (fun x => g (T x)) ρ := hgT.comp_measurable hT
  have hgraph : (∫ x, ‖x - T x‖ ^ 2 ∂ρ) = (∫ x, f x ∂ρ) + (∫ y, g y ∂μ) := by
    rw [← hmap, integral_map hT.aemeasurable hgT.aestronglyMeasurable,
      ← integral_add hf hgComp]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [hhalf, Real.norm_eq_abs, sq_abs, f, g]
    ring
  unfold wassersteinSquared
  apply le_csInf
  · let G : ℝ → ℝ × ℝ := fun x => (x, T x)
    have hG : Measurable G := measurable_id.prodMk hT
    have hcoupling : ρ.map G ∈ Couplings ρ μ := by
      constructor
      · rw [Measure.map_map measurable_fst hG]
        exact Measure.map_id
      · rw [Measure.map_map measurable_snd hG]
        exact hmap
    exact ⟨_, ρ.map G, hcoupling, rfl⟩
  rintro _ ⟨π, hπ, rfl⟩
  obtain ⟨hfst, hsnd⟩ := hπ
  have hfstSq : Integrable ((fun x : ℝ => x ^ 2) ∘ Prod.fst) π := by
    apply Integrable.comp_measurable _ measurable_fst
    rwa [hfst]
  have hsndSq : Integrable ((fun y : ℝ => y ^ 2) ∘ Prod.snd) π := by
    apply Integrable.comp_measurable _ measurable_snd
    rwa [hsnd]
  have hcont : Continuous (fun z : ℝ × ℝ => ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have hcostInt : Integrable (fun z : ℝ × ℝ => ‖z.1 - z.2‖ ^ 2) π := by
    apply ((hfstSq.add hsndSq).const_mul 2).mono' hcont.aestronglyMeasurable
    filter_upwards [] with z
    change ‖‖z.1 - z.2‖ ^ 2‖ ≤ 2 * (z.1 ^ 2 + z.2 ^ 2)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z.1 + z.2)]
  have hfMap : Integrable f (π.map Prod.fst) := by rwa [hfst]
  have hgMap : Integrable g (π.map Prod.snd) := by rwa [hsnd]
  have hfFst : Integrable (fun z : ℝ × ℝ => f z.1) π := hfMap.comp_measurable measurable_fst
  have hgSnd : Integrable (fun z : ℝ × ℝ => g z.2) π := hgMap.comp_measurable measurable_snd
  calc
    (∫ x, ‖x - T x‖ ^ 2 ∂ρ) = (∫ z, f z.1 + g z.2 ∂π) := by
      rw [hgraph, integral_add hfFst hgSnd,
        ← integral_map measurable_fst.aemeasurable hfMap.aestronglyMeasurable,
        ← integral_map measurable_snd.aemeasurable hgMap.aestronglyMeasurable, hfst, hsnd]
    _ ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
      refine integral_mono (hfFst.add hgSnd) hcostInt (fun z => ?_)
      change z.1 ^ 2 / 2 - z.2 ^ 2 ≤ ‖z.1 - z.2‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z.1 - 2 * z.2)]

private theorem noSquareIntegrablePotential (φ : ℝ → ℝ)
    (hφ : IsKantorovichPotential (gaussianReal 0 1) (gaussianReal 0 (1 / 4)) φ) :
    ¬ MemLp φ 2 volume := by
  intro hL2
  obtain ⟨ψ, hφInt, hψInt, hdual, hopt⟩ := hφ
  let ρ := gaussianReal 0 1
  let μ := gaussianReal 0 (1 / 4)
  let T : ℝ → ℝ := fun x => x / 2
  change Integrable φ ρ at hφInt
  have hT : Measurable T := measurable_id.div_const 2
  have hmap : ρ.map T = μ := by
    unfold ρ T μ
    rw [gaussianReal_map_div_const]
    congr 1
    · norm_num
    · apply NNReal.eq
      norm_num
  have hgraphBound : (∫ x, ‖x - T x‖ ^ 2 ∂ρ) ≤ wassersteinSquared ρ μ :=
    graphCostLowerBound (gaussianSquareIntegrable 1) (gaussianSquareIntegrable (1 / 4))
      hT hmap (fun _ => rfl)
  have hgraphInt : Integrable (fun x => ‖x - T x‖ ^ 2) ρ := by
    convert (centeredGaussianMoment 1).2.const_mul (1 / 4 : ℝ) using 1
    funext x
    simp only [T, Real.norm_eq_abs, sq_abs]
    ring
  have hψMap : Integrable ψ (ρ.map T) := by
    rw [hmap]
    exact hψInt
  have hψComp : Integrable (fun x => ψ (T x)) ρ := hψMap.comp_measurable hT
  have hsum : (∫ x, φ x + ψ (T x) ∂ρ) = wassersteinSquared ρ μ := by
    rw [integral_add hφInt hψComp, ← integral_map hT.aemeasurable hψMap.aestronglyMeasurable,
      hmap]
    exact hopt
  have hle : (fun x => φ x + ψ (T x)) ≤ᵐ[ρ] (fun x => ‖x - T x‖ ^ 2) :=
    Filter.Eventually.of_forall (fun x => hdual x (T x))
  -- Optimality forces equality of the dual constraint along the contraction graph.
  have hcontact : ∀ᵐ x ∂ρ, φ x + ψ (T x) = ‖x - T x‖ ^ 2 :=
    (integral_eq_iff_of_ae_le (hφInt.add hψComp) hgraphInt hle).mp <|
      le_antisymm (integral_mono_ae (hφInt.add hψComp) hgraphInt hle)
        (hgraphBound.trans_eq hsum.symm)
  have hvol : (volume : Measure ℝ) ≪ ρ :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero
  -- Testing feasibility at the same target point gives a lower bound on the potential.
  have hlinear : ∀ᵐ x : ℝ ∂volume, φ 1 + x - 1 ≤ φ x := by
    filter_upwards [hvol.ae_eq hcontact] with x hx
    have hy := hdual 1 (T x)
    simp only [T, Real.norm_eq_abs, sq_abs] at hx hy
    linarith [show (1 - x / 2) ^ 2 - (x - x / 2) ^ 2 = 1 - x by ring]
  let s : Set ℝ := Ici (2 - φ 1)
  have hs : MeasurableSet s := measurableSet_Ici
  have hind : MemLp (s.indicator fun _ => (1 : ℝ)) 2 volume := by
    apply hL2.mono (measurable_const.indicator hs).aestronglyMeasurable
    filter_upwards [hlinear] with x hx
    by_cases hxs : x ∈ s
    · have hsx : 2 - φ 1 ≤ x := hxs
      rw [Set.indicator_of_mem hxs, Real.norm_eq_abs, abs_one, Real.norm_eq_abs]
      exact (by linarith : 1 ≤ φ x).trans (le_abs_self _)
    · simp [Set.indicator_of_notMem hxs]
  have hfinite := hind.eLpNorm_lt_top
  have hvols : (volume : Measure ℝ) s = ∞ := Real.volume_Ici
  rw [eLpNorm_indicator_const hs (by norm_num) (by simp), hvols] at hfinite
  simp at hfinite

end OMA.S_mo_327576

open OMA.S_mo_327576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327576.main) := by
  intro h
  obtain ⟨φ, hφ, hL2, _⟩ := h ℝ volume inferInstance (gaussianReal 0 (1 / 4))
    (gaussianReal 0 1) (centeredGaussianMoment _) (centeredGaussianMoment _)
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  exact noSquareIntegrablePotential φ hφ hL2
