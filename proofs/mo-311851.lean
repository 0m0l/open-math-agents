import OMAStatements.S_mo_311851
import Mathlib

open scoped ZeroAtInfty
open MeasureTheory Set

private lemma regular_of_le_finite_innerRegular {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] {ρ m : Measure Y} [IsFiniteMeasure m]
    [m.InnerRegularCompactLTTop] (hle : ρ ≤ m) : ρ.Regular := by
  letI : IsFiniteMeasure ρ := isFiniteMeasure_of_le m hle
  letI : ρ.InnerRegularCompactLTTop := ⟨by
    intro A hA r hr
    have hrε : ρ A - r ≠ 0 := (tsub_pos_of_lt hr).ne'
    obtain ⟨K, hKA, hK, hε⟩ := hA.1.exists_isCompact_sdiff_lt (measure_ne_top m A) hrε
    refine ⟨K, hKA, hK, lt_of_not_ge ?_⟩
    intro hKr
    have hsmall := (hle (A \ K)).trans_lt hε
    have hsum := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top ρ K) hsmall hKr
    have htotal := measure_sdiff_add_inter (μ := ρ) A hK.measurableSet
    rw [inter_eq_right.mpr hKA] at htotal
    rw [tsub_add_cancel_of_le hr.le, htotal] at hsum
    exact lt_irrefl _ hsum⟩
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_311851.main := by
  intro X 𝕜 _ _ _ _ _ _ A _hA
  -- 1. Canonical evaluation map J : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜)
  let J : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜) :=
    { toFun := fun a => ⟨fun ℓ => ℓ a, WeakDual.eval_continuous a⟩
      map_add' := fun a b => by ext ℓ; exact map_add ℓ a b
      map_smul' := fun c a => by ext ℓ; exact map_smul ℓ c a }
  have hJ_inj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hnorm_ne : ‖a‖ ≠ 0 := fun h => hne (Subtype.ext (norm_eq_zero.mp h))
    obtain ⟨ℓ, _, hℓa⟩ := exists_dual_vector 𝕜 a hnorm_ne
    have h0 : ℓ a = 0 := congrFun (congrArg DFunLike.coe ha) ℓ
    rw [h0] at hℓa
    exact hnorm_ne (by simpa using congr_arg RCLike.re hℓa.symm)
  -- 2. Closed subset S := Set.univ of WeakDual 𝕜 A
  let S : Set (WeakDual 𝕜 A) := Set.univ
  -- 3. Point-evaluation map δ : C(X, S)
  let evalCLM : X → WeakDual 𝕜 A := fun x =>
    LinearMap.mkContinuous
      { toFun := fun a : A => (a.val : C₀(X, 𝕜)) x
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
      1
      (fun a => by
        simpa [one_mul] using BoundedContinuousFunction.norm_coe_le_norm a.val.toBCF x)
  have heval_cont : Continuous evalCLM := WeakDual.continuous_of_continuous_eval fun a => a.val.continuous
  let δ : C(X, S) := ⟨fun x => ⟨evalCLM x, Set.mem_univ _⟩, heval_cont.subtype_mk _⟩
  refine ⟨J, hJ_inj, fun a ℓ => rfl, S, isClosed_univ, δ, fun x a => rfl, ?_⟩
  dsimp only
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  intro F μ hfin hreg _hnorm hF
  have : IsFiniteMeasure μ.variation := hfin
  have : μ.variation.Regular := hreg
  have hδ_meas : Measurable δ := δ.continuous.measurable
  have : IsFiniteMeasure (μ.variation.map δ) := Measure.isFiniteMeasure_map μ.variation δ
  have : (μ.variation.map δ).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous δ.continuous
  refine ⟨μ.map δ, regular_of_le_finite_innerRegular μ.variation_map_le, fun E hE => μ.map_apply hδ_meas hE, fun a => ?_⟩
  rw [hF a]
  exact (VectorMeasure.integral_map hδ_meas ((WeakDual.eval_continuous a).comp continuous_subtype_val).aestronglyMeasurable
    (Integrable.of_bound a.val.continuous.aestronglyMeasurable ‖a.val‖
      (ae_of_all _ fun x => BoundedContinuousFunction.norm_coe_le_norm a.val.toBCF x))).symm
