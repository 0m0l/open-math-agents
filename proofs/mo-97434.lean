import OMAStatements.S_mo_97434
import Mathlib

/-!
Proof of the simple Markov property in the form of MathOverflow 97434.

1. `transfer`: two processes that agree almost surely at every fixed time give the same
   probability to every set of paths that is measurable for the product sigma-algebra (the sets
   with this property form a sigma-algebra that contains the generators).
2. `core`: for a pre-Brownian motion with measurable coordinates, the shifted process
   `B (τ + s) - B τ` is pre-Brownian (`IsPreBrownianReal.shift`), hence has the same law on path
   space (`IsProjectiveLimit.unique`), and is independent of `B τ`
   (`IsPreBrownianReal.indepFun_shift`). So the joint law of `B τ` and the shifted path is the
   product of the normal law and the law of `B`, and the product formula for measures gives the
   identity with the normal law as kernel.
3. The solution replaces `B` by a modification with measurable coordinates and rewrites the
   normal law through its density.
-/

namespace OMA.P_mo_97434

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal OMA.S_mo_97434
open scoped NNReal

lemma transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (h : ∀ t, X t =ᵐ[P] Y t) {S : Set (ℝ≥0 → ℝ)} (hS : MeasurableSet S) :
    P {ω | (fun t => X t ω) ∈ S} = P {ω | (fun t => Y t ω) ∈ S} := by
  let m' : MeasurableSpace (ℝ≥0 → ℝ) :=
    { MeasurableSet' := fun S => ∀ᵐ ω ∂P, ((fun t => X t ω) ∈ S ↔ (fun t => Y t ω) ∈ S)
      measurableSet_empty := by simp
      measurableSet_compl := fun S hS => by
        filter_upwards [hS] with ω hω
        simp [hω]
      measurableSet_iUnion := fun f hf => by
        filter_upwards [ae_all_iff.2 hf] with ω hω
        simp [hω] }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)) ≤ m' := by
    refine iSup_le fun t => ?_
    rintro _ ⟨U, hU, rfl⟩
    show ∀ᵐ ω ∂P, _
    filter_upwards [h t] with ω hω
    simp [hω]
  have h3 : ∀ᵐ ω ∂P, ((fun t => X t ω) ∈ S ↔ (fun t => Y t ω) ∈ S) := hle S hS
  apply measure_congr
  filter_upwards [h3] with ω hω
  exact propext hω

lemma core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (ε τ : ℝ≥0) (hτε : τ < ε)
    (A : Set (ℝ≥0 → ℝ)) (hA : MeasurableSet A) (hAε : DependsOnlyAfter ε A) (x : ℝ) :
    P {ω | (fun t : ℝ≥0 => x + B t ω) ∈ A} =
        ∫⁻ y, P {ω | (fun t : ℝ≥0 => x + y + B t ω) ∈ delayed τ A} ∂(gaussianReal 0 τ) ∧
      Measurable (fun y : ℝ => P {ω | (fun t : ℝ≥0 => x + y + B t ω) ∈ delayed τ A}) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set Φ : Ω → (ℝ≥0 → ℝ) := fun ω t => B t ω with hΦ
  have hΦm : Measurable Φ := measurable_pi_lambda _ hBm
  set Φ' : Ω → (ℝ≥0 → ℝ) := fun ω t => B (τ + t) ω - B τ ω with hΦ'
  have hΦ'm : Measurable Φ' := measurable_pi_lambda _ fun t => (hBm _).sub (hBm _)
  have hlim : ∀ {C : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal C P → (∀ t, Measurable (C t)) →
      IsProjectiveLimit (P.map (fun ω t => C t ω)) projectiveFamily := by
    intro C hC hCm I
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_lambda _ hCm)]
    exact (hC.hasLaw I).map_eq
  have hlaw : P.map Φ' = P.map Φ :=
    (hlim (hB.shift τ) (fun t => (hBm _).sub (hBm _))).unique (hlim hB hBm)
  have hind : IndepFun (B τ) Φ' P := by
    have h := (hB.indepFun_shift τ).symm
    exact h.comp (measurable_pi_apply (⟨τ, le_refl τ⟩ : Set.Iic τ)) measurable_id
  have hjoint : P.map (fun ω => (B τ ω, Φ' ω)) = (gaussianReal 0 τ).prod (P.map Φ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hBm τ).aemeasurable hΦ'm.aemeasurable).1 hind,
      hlaw, (hB.hasLaw_eval τ).map_eq]
  set E : Set (ℝ × (ℝ≥0 → ℝ)) := {p | (fun s : ℝ≥0 => x + p.1 + p.2 s) ∈ delayed τ A} with hE
  have hEm : MeasurableSet E := by
    have : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => fun t : ℝ≥0 => x + p.1 + p.2 (t - τ)) := by
      fun_prop
    exact this hA
  have hev : {ω | (fun t : ℝ≥0 => x + B t ω) ∈ A} = (fun ω => (B τ ω, Φ' ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hE, delayed]
    apply hAε
    intro t ht
    have : τ + (t - τ) = t := add_tsub_cancel_of_le (hτε.le.trans ht.le)
    simp [hΦ', this]
  have hslice : ∀ y : ℝ, P {ω | (fun t : ℝ≥0 => x + y + B t ω) ∈ delayed τ A} =
      (P.map Φ) (Prod.mk y ⁻¹' E) := by
    intro y
    rw [Measure.map_apply hΦm (measurable_prodMk_left hEm)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hev, ← Measure.map_apply (by fun_prop) hEm, hjoint, Measure.prod_apply hEm]
    simp_rw [hslice]
  · simp_rw [hslice]
    exact measurable_measure_prodMk_left hEm

end OMA.P_mo_97434

open MeasureTheory ProbabilityTheory OMA.S_mo_97434 OMA.P_mo_97434

theorem OMA.solution : type_of% @OMA.S_mo_97434.main := by
  intro Ω _ P B hB ε τ hτ hτε A hA hAε x
  have hB' := hB.toIsPreBrownianReal
  have : IsProbabilityMeasure P := hB'.isGaussianProcess.isProbabilityMeasure
  set C : NNReal → Ω → ℝ := fun t => (hB'.aemeasurable t).mk (B t) with hCdef
  have hCm : ∀ t, Measurable (C t) := fun t => (hB'.aemeasurable t).measurable_mk
  have hBC : ∀ t, B t =ᵐ[P] C t := fun t => (hB'.aemeasurable t).ae_eq_mk
  have hC : IsPreBrownianReal C P := hB'.congr hBC
  have key : ∀ (z : ℝ) (S : Set (NNReal → ℝ)), MeasurableSet S → prob P B z S = prob P C z S := by
    intro z S hS
    unfold prob
    congr 1
    exact transfer (X := fun t ω => z + B t ω) (Y := fun t ω => z + C t ω)
      (fun t => by filter_upwards [hBC t] with ω hω; simp [hω]) hS
  have hdel : MeasurableSet (delayed τ A) := by
    have : Measurable (fun w : NNReal → ℝ => fun t : NNReal => w (t - τ)) := by fun_prop
    exact this hA
  rw [key x A hA]
  simp_rw [key _ _ hdel]
  obtain ⟨h1, h2⟩ := core hC hCm ε τ hτε A hA hAε x
  unfold prob
  rw [h1, ← integral_toReal h2.aemeasurable (ae_of_all _ fun y => measure_lt_top _ _),
    integral_gaussianReal_eq_integral_smul hτ.ne']
  congr 1
  ext y
  simp [gaussianPDFReal]
  ring
