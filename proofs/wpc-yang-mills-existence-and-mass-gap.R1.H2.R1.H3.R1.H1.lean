import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
# Proof of Two-Point Centered-Trace Vanishing under Trivial Energy Spectrum (H1)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H1`:
if the energy–momentum spectral projection vanishes on `{p | 0 < time p ∧ time p < m + 1}` for
all `m : ℕ`, then every state collapses to a scalar multiple of the vacuum `T.theory.fields.vacuum.1`,
and all two-point Wightman vacuum expectations of `T.centeredTrace` vanish identically.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter

namespace YMVacuumCollapseProof

/-- Disjoint decomposition of `(0, ∞)` into bounded energy shells `[m, m + 1) ∩ (0, ∞)`. -/
def energyShell (m : ℕ) : Set Spacetime :=
  {p | (m : ℝ) ≤ time p ∧ 0 < time p ∧ time p < (m : ℝ) + 1}

lemma energyShell_measurable (m : ℕ) : MeasurableSet (energyShell m) := by
  have hcont : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  unfold energyShell
  exact (measurableSet_le measurable_const hcont.measurable).inter
    ((measurableSet_lt measurable_const hcont.measurable).inter
      (measurableSet_lt hcont.measurable measurable_const))

lemma energyShell_pairwise_disjoint : Pairwise (Function.onFun Disjoint energyShell) := by
  intro i j hij
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro p hpi hpj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hpi.2.2, hpj.1]
  · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hpj.2.2, hpi.1]

lemma iUnion_energyShell : (⋃ m : ℕ, energyShell m) = {p | 0 < time p} := by
  ext p
  simp only [mem_iUnion, energyShell, mem_ofPred_eq]
  constructor
  · rintro ⟨m, _, hp, _⟩; exact hp
  · intro hp
    refine ⟨⌊time p⌋₊, Nat.floor_le hp.le, hp, ?_⟩
    exact Nat.lt_floor_add_one (time p)

lemma proj_energyShell_eq_zero {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (m : ℕ) :
    W.energyMomentum.projection (energyShell m) = 0 := by
  have hmeas_shell := energyShell_measurable m
  have hmeas_band : MeasurableSet {p | 0 < time p ∧ time p < (m : ℝ) + 1} := by
    have hcont : Continuous time := (EuclideanSpace.proj timeAxis).continuous
    exact (measurableSet_lt measurable_const hcont.measurable).inter
      (measurableSet_lt hcont.measurable measurable_const)
  have hinter : energyShell m ∩ {p | 0 < time p ∧ time p < (m : ℝ) + 1} = energyShell m := by
    ext p; simp only [mem_inter_iff, energyShell, mem_ofPred_eq]; tauto
  rw [← hinter, ← W.energyMomentum.intersection hmeas_shell hmeas_band, hband m, ContinuousLinearMap.comp_zero]

lemma proj_pos_time_eq_zero {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0) :
    W.energyMomentum.projection {p | 0 < time p} = 0 := by
  ext state
  have hsum := W.energyMomentum.countablyAdditive energyShell energyShell_measurable
    energyShell_pairwise_disjoint state
  have hzero_terms : ∀ m : ℕ, W.energyMomentum.projection (energyShell m) state = 0 := fun m => by
    rw [proj_energyShell_eq_zero W hband m, zero_apply]
  simp only [hzero_terms] at hsum
  rw [← iUnion_energyShell, zero_apply]
  exact hsum.unique hasSum_zero

lemma diag_apply_eq_zero_of_proj {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (ψ : H.carrier) {S : Set Spacetime} (hmeas : MeasurableSet S)
    (hproj : W.energyMomentum.projection S = 0) :
    W.energyMomentum.diagonal ψ S = 0 := by
  have hid := W.energyMomentum.diagonalIdentity hmeas ψ
  rw [hproj, zero_apply, inner_zero_right] at hid
  have hreal : (W.energyMomentum.diagonal ψ).real S = 0 := Complex.ofReal_eq_zero.mp hid
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  rcases hreal with h0 | htop
  · exact h0
  · exact absurd htop (measure_ne_top (W.energyMomentum.diagonal ψ) S)

lemma diag_compl_zero_eq_zero {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hw0 : W.W0) (ψ : H.carrier)
    (hpos : W.energyMomentum.projection {p | 0 < time p} = 0) :
    (W.energyMomentum.diagonal ψ) ({0}ᶜ) = 0 := by
  have hcont : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hsub : ({0} : Set Spacetime)ᶜ ⊆ forwardConeᶜ ∪ {p | 0 < time p} := by
    intro p hp
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, forwardCone, mem_ofPred_eq] at hp ⊢
    by_cases hgt : 0 < time p
    · exact Or.inr hgt
    · left
      push Not at hgt
      by_cases hlt : time p < 0
      · have hnorm : 0 ≤ ‖spatial p‖ := norm_nonneg _
        linarith
      · have htime0 : time p = 0 := le_antisymm hgt (not_lt.mp hlt)
        have hsp_ne : spatial p ≠ 0 := by
          intro hsp0
          apply hp
          ext i
          fin_cases i
          · exact congr_fun (congr_arg WithLp.ofLp hsp0) 0
          · exact congr_fun (congr_arg WithLp.ofLp hsp0) 1
          · exact congr_fun (congr_arg WithLp.ofLp hsp0) 2
          · exact htime0
        have hsp_pos : 0 < ‖spatial p‖ := norm_pos_iff.mpr hsp_ne
        linarith
  have hmeas_fc : MeasurableSet forwardConeᶜ := by
    dsimp [forwardCone]
    have hsp_cont : Continuous spatial := by unfold spatial; fun_prop
    exact (isClosed_le (continuous_norm.comp hsp_cont) hcont).isOpen_compl.measurableSet
  have hmeas_pos : MeasurableSet {p | 0 < time p} :=
    (measurableSet_lt measurable_const hcont.measurable)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact diag_apply_eq_zero_of_proj W ψ hmeas_fc hw0.positiveEnergy
  · exact diag_apply_eq_zero_of_proj W ψ hmeas_pos hpos

lemma state_eq_scalar_vacuum {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hw0 : W.W0)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (ψ : H.carrier) :
    ∃ scalar : ℂ, scalar • W.fields.vacuum.1 = ψ := by
  have hpos := proj_pos_time_eq_zero W hband
  have hzero := diag_compl_zero_eq_zero W hw0 ψ hpos
  apply hw0.uniqueVacuum
  intro x
  let μ := W.energyMomentum.diagonal ψ
  have hint : ∀ y, Integrable (fun p : Spacetime =>
      Complex.exp ((inner ℝ p y : ℂ) * Complex.I)) μ := fun y =>
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by
      have := Complex.norm_exp_ofReal_mul_I (inner ℝ p y)
      linarith)
  have hchar : charFun μ x = charFun μ 0 := by
    rw [charFun_apply, charFun_apply,
        ← integral_add_compl (measurableSet_singleton 0) (hint x),
        ← integral_add_compl (measurableSet_singleton 0) (hint 0)]
    have hz1 : ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp ((inner ℝ p x : ℂ) * Complex.I) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    have hz2 : ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp ((inner ℝ p 0 : ℂ) * Complex.I) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    rw [hz1, hz2, add_zero, add_zero]
    simp
  have hinner : inner ℂ ψ (W.translations.operator x ψ) = inner ℂ ψ ψ := by
    rw [← hw0.spectralRepresentation ψ x, hchar,
        hw0.spectralRepresentation ψ 0, W.translations.identity,
        ContinuousLinearMap.id_apply]
  have hsub0 : W.translations.operator x ψ - ψ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_conj_symm (W.translations.operator x ψ) ψ, hinner, inner_self_eq_norm_sq_to_K,
        W.translations.unitary x ψ]
    simp
  exact sub_eq_zero.mp hsub0

end YMVacuumCollapseProof

open YMVacuumCollapseProof

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H1 := by
  intro g C order T k _hn _hsimple _hreg _hord hprop _hcurv _hstress hband f₁ f₂
  let lbl := T.toLabel 4 T.centeredTrace
  obtain ⟨scalar, hsc⟩ := state_eq_scalar_vacuum T.theory hprop.reconstruction.wightman.w0 hband
    (T.theory.fields.field lbl f₂ T.theory.fields.vacuum).1
  have hsc_sub : scalar • T.theory.fields.vacuum = T.theory.fields.field lbl f₂ T.theory.fields.vacuum :=
    Subtype.ext hsc
  have hvec2 : T.theory.fields.vacuumExpectation
      ![lbl, lbl] ![f₁, f₂] =
      inner ℂ T.theory.fields.vacuum.1
        (T.theory.fields.field lbl f₁ (T.theory.fields.field lbl f₂ T.theory.fields.vacuum)).1 := by
    unfold FieldSystem.vacuumExpectation
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    rfl
  have hcent : inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field lbl f₁ T.theory.fields.vacuum).1 = 0 :=
    hprop.nonfree.centered f₁
  rw [hvec2, ← hsc_sub, map_smul, Submodule.coe_smul, inner_smul_right, hcent, mul_zero]
