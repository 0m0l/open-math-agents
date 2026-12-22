import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1

/-!
# Proof of `wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1`

If the joint energy-momentum spectral projection vanishes on every finite positive-energy
band `(0, m + 1)`, then every diagonal spectral measure is supported at `{0}`, every state
is translation-invariant and hence a scalar multiple of the vacuum, and all two-point
Wightman vacuum expectations of `centeredTrace` vanish.
-/

noncomputable section

namespace OMA.Proof_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set
open scoped Topology InnerProductSpace

private lemma continuous_time : Continuous time :=
  PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

private lemma continuous_spatial : Continuous spatial :=
  (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)

private lemma measurableSet_forwardCone_compl : MeasurableSet (forwardConeᶜ : Set Spacetime) :=
  (isClosed_le continuous_spatial.norm continuous_time).isOpen_compl.measurableSet

private lemma measurableSet_energyBand (m : ℕ) :
    MeasurableSet {p : Spacetime | 0 < time p ∧ time p < (m : ℝ) + 1} :=
  ((isOpen_lt continuous_const continuous_time).inter
    (isOpen_lt continuous_time continuous_const)).measurableSet

private lemma diagonal_eq_zero_of_proj_eq_zero {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) (state : H.carrier) {s : Set Spacetime}
    (hs : MeasurableSet s) (hproj : E.projection s = 0) :
    E.diagonal state s = 0 := by
  have hreal : (E.diagonal state).real s = 0 := by
    have hid := E.diagonalIdentity hs state
    rw [hproj, zero_apply, inner_zero_right] at hid
    exact Complex.ofReal_eq_zero.mp hid
  have hne : E.diagonal state s ≠ ⊤ := MeasureTheory.measure_ne_top (E.diagonal state) s
  rw [MeasureTheory.Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right hne

private lemma compl_zero_subset_cone_union_bands :
    ({0} : Set Spacetime)ᶜ ⊆
      forwardConeᶜ ∪ ⋃ m : ℕ, {p : Spacetime | 0 < time p ∧ time p < (m : ℝ) + 1} := by
  intro p hp
  by_cases hcone : p ∈ forwardCone
  · right
    have htime_pos : 0 < time p := by
      by_contra hle
      push Not at hle
      have hsp_le : ‖spatial p‖ ≤ 0 := le_trans hcone hle
      have hsp_zero : spatial p = 0 := norm_le_zero_iff.mp hsp_le
      have htime_zero : time p = 0 := le_antisymm hle (le_trans (norm_nonneg _) hcone)
      apply hp
      rw [mem_singleton_iff]
      ext a
      refine Fin.lastCases ?_ ?_ a
      · exact htime_zero
      · intro i
        have hi := congrArg (fun v : Space => v i) hsp_zero
        exact hi
    exact mem_iUnion.mpr ⟨Nat.floor (time p), htime_pos, Nat.lt_floor_add_one (time p)⟩
  · left
    exact hcone

private lemma diagonal_compl_zero_eq_zero {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) :
    T.energyMomentum.diagonal state ({0}ᶜ) = 0 := by
  refine measure_mono_null compl_zero_subset_cone_union_bands ?_
  refine measure_union_null ?_ ?_
  · exact diagonal_eq_zero_of_proj_eq_zero T.energyMomentum state
      measurableSet_forwardCone_compl hw0.positiveEnergy
  · refine measure_iUnion_null fun m => ?_
    exact diagonal_eq_zero_of_proj_eq_zero T.energyMomentum state
      (measurableSet_energyBand m) (hvan m)

private lemma translation_invariant_of_zero_bands {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) (x : Spacetime) :
    T.translations.operator x state = state := by
  have hnull := diagonal_compl_zero_eq_zero T hw0 hvan state
  have hae : ∀ᵐ p ∂(T.energyMomentum.diagonal state), p = 0 := by
    rw [MeasureTheory.ae_iff]
    exact hnull
  have hchar : charFun (T.energyMomentum.diagonal state) x =
      charFun (T.energyMomentum.diagonal state) 0 := by
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply]
    refine MeasureTheory.integral_congr_ae (hae.mono fun p hp => ?_)
    simp [hp]
  have hinner : inner ℂ state (T.translations.operator x state) = inner ℂ state state := by
    calc
      inner ℂ state (T.translations.operator x state)
          = charFun (T.energyMomentum.diagonal state) x := (hw0.spectralRepresentation state x).symm
      _ = charFun (T.energyMomentum.diagonal state) 0 := hchar
      _ = inner ℂ state (T.translations.operator 0 state) := hw0.spectralRepresentation state 0
      _ = inner ℂ state state := by rw [T.translations.identity, ContinuousLinearMap.id_apply]
  have hnorm_sq : ‖T.translations.operator x state - state‖ ^ 2 = 0 := by
    have hre : RCLike.re (inner ℂ (T.translations.operator x state) state) = ‖state‖ ^ 2 := by
      rw [inner_re_symm, hinner, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [norm_sub_sq (𝕜 := ℂ), T.translations.unitary x state, hre]
    ring
  have hnorm : ‖T.translations.operator x state - state‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma exists_smul_vacuum {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) :
    ∃ c : ℂ, c • T.fields.vacuum.1 = state :=
  hw0.uniqueVacuum state (translation_invariant_of_zero_bands T hw0 hvan state)

end OMA.Proof_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open OMA.Proof_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H1 := by
  intro g C order T k _hn _hsimple _hreg _hord hprop _hcurv _hstress hvan f₁ f₂
  have hw0 := hprop.reconstruction.wightman.w0
  have hnormVac := hprop.reconstruction.wightman.w1.domain.normalizedVacuum
  let lbl := T.toLabel 4 T.centeredTrace
  let ψ : T.theory.fields.domain := T.theory.fields.field lbl f₂ T.theory.fields.vacuum
  obtain ⟨c, hc⟩ := exists_smul_vacuum T.theory hw0 hvan ψ.1
  have hcent : inner ℂ T.theory.fields.vacuum.1 ψ.1 = 0 := hprop.nonfree.centered f₂
  have hc0 : c = 0 := by
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hnormVac] at hcent
    simpa using hcent
  have hψ0 : ψ = 0 := by
    apply Subtype.ext
    rw [← hc, hc0, zero_smul]
    rfl
  change inner ℂ T.theory.fields.vacuum.1
    (T.theory.fields.vector (List.ofFn fun i : Fin 2 =>
      ((![lbl, lbl] : Fin 2 → T.labels.carrier) i, (![f₁, f₂] : Fin 2 → TestFunction) i))).1 = 0
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, FieldSystem.vector]
  change inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field lbl f₁ ψ).1 = 0
  rw [hψ0, map_zero]
  simp

end
