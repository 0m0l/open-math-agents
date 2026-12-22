import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1
import Mathlib
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Matrix MeasureTheory Set Filter Function Metric Bornology
open scoped InnerProductSpace Topology BigOperators Matrix.Norms.L2Operator

namespace YMTheory2

abbrev Mone := (⊤ : Submodule ℂ ℂ)

def Iₗ : TestFunction →ₗ[ℂ] ℂ := (SchwartzMap.integralCLM ℂ volume).toLinearMap

def smOpPoint (c : ℂ) : Mone →ₗ[ℂ] Mone :=
  { toFun := fun s => ⟨c * s.1, Submodule.mem_top⟩,
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [Submodule.coe_add, Submodule.coe_mk]
      ring_nf
    map_smul' := by
      intro z x
      apply Subtype.ext
      simp [Submodule.coe_mk]
      ring_nf }

def smearOp (ℓ : ℂ) (t : TestFunction) : Mone →ₗ[ℂ] Mone :=
  smOpPoint (ℓ • Iₗ t)

def fieldMid (ℓ : ℂ) : TestFunction →ₗ[ℂ] Mone →ₗ[ℂ] Mone :=
  { toFun := smearOp ℓ,
    map_add' := by
      intro t u
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [smOpPoint, smearOp, Iₗ, Submodule.coe_mk, LinearMap.map_add, mul_add]
      ring_nf
    map_smul' := by
      intro z t
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [smOpPoint, smearOp, Iₗ, Submodule.coe_mk]
      ring_nf }

def fieldOuter : ℂ →ₗ[ℂ] (TestFunction →ₗ[ℂ] Mone →ₗ[ℂ] Mone) :=
  { toFun := fieldMid,
    map_add' := by
      intro a b
      refine LinearMap.ext fun t => ?_
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [fieldMid, smearOp, smOpPoint, Iₗ, Submodule.coe_mk]
      ring_nf
    map_smul' := by
      intro z a
      refine LinearMap.ext fun t => ?_
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [fieldMid, smearOp, smOpPoint, Iₗ, Submodule.coe_mk]
      ring_nf }

def L1 : ProperLorentz :=
  ⟨1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) = 1
      exact LinearMap.det_id
    · intro x
      rfl
    · intro x
      rfl⟩

def Lmul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.1 * h.1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (g.1.val.toLinearMap.comp h.1.val.toLinearMap) = 1
      rw [LinearMap.det_comp, g.2.1, h.2.1, mul_one]
    · intro x
      change minkowskiSquare (g.1.val (h.1.val x)) = _
      rw [g.2.2.1, h.2.2.1]
    · intro x
      change g.1.val (h.1.val x) ∈ forwardCone ↔ x ∈ forwardCone
      exact (g.2.2.2 _).trans (h.2.2.2 _)⟩

private theorem shift_growth (b : Spacetime) :
    (fun x : Spacetime => x - b).HasTemperateGrowth := by
  exact (ContinuousLinearMap.id ℝ Spacetime).hasTemperateGrowth.sub (by fun_prop)

private theorem shift_isometry (b : Spacetime) : Isometry (fun x : Spacetime => x - b) :=
  Isometry.of_dist_eq fun x y => dist_sub_right x y b

private def pullTest (s : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (shift_growth s.2) (shift_isometry s.2).antilipschitz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime s.1.val⁻¹) f)

theorem det1_vol {L : Spacetime →ₗ[ℝ] Spacetime} (hL : LinearMap.det L = 1) :
    Measure.map L volume = volume := by
  have hf : LinearMap.det L ≠ 0 := by rw [hL]; norm_num
  rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) (f := L) hf, hL]
  · simp [ENNReal.ofReal_one, inv_one, abs_one, one_smul]

theorem vol_shift (b : Spacetime) :
    Measure.map (fun x : Spacetime => x - b) volume = volume := by
  have hform : (fun x : Spacetime => x - b) = (fun x : Spacetime => (-b) + x) := by
    ext x; rw [sub_eq_add_neg, add_comm]
  rw [hform]
  exact MeasureTheory.map_add_left_eq_self volume (-b)

theorem vol_affine {Linv : Spacetime →L[ℝ] Spacetime} (hL : LinearMap.det Linv.toLinearMap = 1)
    (b : Spacetime) :
    Measure.map (fun x : Spacetime => Linv (x - b)) volume = volume := by
  have hf : LinearMap.det Linv.toLinearMap ≠ 0 := by rw [hL]; norm_num
  have hlin : Measure.map (Linv : Spacetime → Spacetime) volume = volume := by
    have : (Linv : Spacetime → Spacetime) = (Linv.toLinearMap : Spacetime → Spacetime) := by
      ext x; rfl
    rw [this, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := volume) (f := Linv.toLinearMap) hf, hL]
    simp [ENNReal.ofReal_one, inv_one, abs_one, one_smul]
  have hsh : Measure.map (fun x : Spacetime => x - b) volume = volume := vol_shift b
  have hcomp : Measure.map (fun x : Spacetime => Linv (x - b)) volume =
      (Measure.map (fun x : Spacetime => x - b) volume).map Linv := by
    rw [MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hcomp, hsh, hlin]

abbrev Hone : HilbertSpace where
  carrier := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

abbrev Lone : FieldLabels where
  carrier := ℂ
  addCommGroup := inferInstance
  module := inferInstance

private def fieldsOne : FieldSystem Hone Lone where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), Submodule.mem_top⟩
  field := fieldOuter

private def translationsOne : TranslationAction Hone where
  operator _ := ContinuousLinearMap.id ℂ Hone.carrier
  identity := rfl
  add _ _ := by simp
  unitary _ state := by simp
  stronglyContinuous _ := continuous_const

open scoped Classical in
private noncomputable def projAt (A : Set Spacetime) : Hone.carrier →L[ℂ] Hone.carrier :=
  if (0 : Spacetime) ∈ A then ContinuousLinearMap.id ℂ Hone.carrier else 0

open scoped Classical in
private theorem projAt_apply (A : Set Spacetime) (s : Hone.carrier) :
    projAt A s = if (0 : Spacetime) ∈ A then s else 0 := by
  by_cases h : (0 : Spacetime) ∈ A <;> simp [projAt, h]

private def momentumOne : EnergyMomentumMeasure Hone where
  projection A := projAt A
  empty := by
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_neg (by simp : (0 : Spacetime) ∉ (∅ : Set Spacetime))]
    rfl
  univ := by
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_pos (Set.mem_univ (0 : Spacetime))]
    rfl
  intersection {left right} _ _ := by
    apply ContinuousLinearMap.ext
    intro s
    show (projAt left) ((projAt right) s) = (projAt (left ∩ right)) s
    rw [projAt_apply, projAt_apply, projAt_apply]
    split_ifs with h1 h2 h3 <;> simp_all [Set.mem_inter_iff]
  selfAdjoint {region} _ := by
    by_cases h : (0 : Spacetime) ∈ region
    · have hid : projAt region = ContinuousLinearMap.id ℂ Hone.carrier := by
        apply ContinuousLinearMap.ext
        intro s
        rw [projAt_apply, if_pos h]
        rfl
      rw [hid]
      exact ContinuousLinearMap.adjoint_id
    · have hz : projAt region = 0 := by
        apply ContinuousLinearMap.ext
        intro s
        rw [projAt_apply, if_neg h]
        rfl
      rw [hz]
      exact map_zero _
  countablyAdditive regions _ disjoint state := by
    by_cases h0 : ∃ i, (0 : Spacetime) ∈ regions i
    · obtain ⟨i, hi⟩ := h0
      have hdisj : ∀ j, j ≠ i → (0 : Spacetime) ∉ regions j := by
        intro j hj hjz
        exact Set.disjoint_left.mp (disjoint hj) hjz hi
      have hterm : ∀ j, projAt (regions j) state = if j = i then state else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [projAt_apply, if_pos hi]
          simp
        · rw [projAt_apply, if_neg (hdisj j hj), if_neg hj]
      have hmem : (0 : Spacetime) ∈ ⋃ i, regions i := Set.mem_iUnion_of_mem i hi
      have htarget : projAt (⋃ i, regions i) state = state := by
        rw [projAt_apply, if_pos hmem]
      rw [htarget]
      simp only [hterm]
      exact hasSum_ite_eq i state
    · have hall : ∀ i, (0 : Spacetime) ∉ regions i := by
        intro m hm
        exact h0 ⟨m, hm⟩
      have hterm : ∀ j, projAt (regions j) state = 0 := by
        intro j
        rw [projAt_apply, if_neg (hall j)]
      have htarget : projAt (⋃ i, regions i) state = 0 := by
        have hmem : (0 : Spacetime) ∉ ⋃ i, regions i := by
          intro hm
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
          exact hall i hi
        rw [projAt_apply, if_neg hmem]
      rw [htarget]
      simp only [hterm]
      exact hasSum_zero
  diagonal s := (ENNReal.ofReal (‖s‖ ^ 2)) • Measure.dirac (0 : Spacetime)
  finite s := by
    refine ⟨?_⟩
    have h : (((ENNReal.ofReal (‖s‖ ^ 2)) • Measure.dirac (0 : Spacetime)) Set.univ)
        = ENNReal.ofReal (‖s‖ ^ 2) := by
      rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ (0 : Spacetime)), mul_one]
    rw [h]
    exact ENNReal.ofReal_lt_top
  diagonalIdentity {region} hmeas state := by
    by_cases h : (0 : Spacetime) ∈ region
    · have hd : ((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime)) region
          = ENNReal.ofReal (‖state‖ ^ 2) := by
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
          MeasureTheory.Measure.dirac_apply_of_mem h, mul_one]
      show (((ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime)).real region : ℝ) : ℂ)
          = inner ℂ state (projAt region state)
      rw [MeasureTheory.measureReal_def, hd, ENNReal.toReal_ofReal (sq_nonneg ‖state‖),
        projAt_apply, if_pos h]
      simp [inner_self_eq_norm_sq_to_K]
    · have hd : ((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime)) region = 0 := by
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
        by_cases hd0 : (0 : Spacetime) ∈ region
        · rw [MeasureTheory.Measure.dirac_apply_of_mem hd0, mul_one]
          exfalso
          exact h hd0
        · rw [MeasureTheory.Measure.dirac_apply]
          simp only [Set.indicator_of_notMem hd0]
          simp
      show (((ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime)).real region : ℝ) : ℂ)
          = inner ℂ state (projAt region state)
      rw [MeasureTheory.measureReal_def, hd]
      rw [projAt_apply, if_neg h]
      simp [RCLike.inner_apply]

private def actionOne : PoincareAction Hone Lone where
  Symmetry := PoincareCoordinates
  one := ⟨(L1, 0)⟩
  mul := ⟨fun g h => (Lmul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  topology := inferInstance
  onStates _ := ContinuousLinearMap.id ℂ Hone.carrier
  onLabels _ := LinearEquiv.refl ℂ ℂ
  onTests := pullTest
  pureTranslation x := (L1, x)
  identity := rfl
  composition _ _ := by simp
  unitary _ state := by simp
  stronglyContinuous _ := continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates _ _ := ⟨rfl, rfl⟩
  translationCoordinates _ := ⟨rfl, rfl⟩
  pullback _ _ _ := rfl
  translationZero := rfl
  translationAdd x y := by
    change (L1, x + y) = (Lmul L1 L1, L1.val.val y + x)
    have h : L1 = Lmul L1 L1 := Subtype.ext (by simp [L1, Lmul])
    exact Prod.ext h (by change x + y = y + x; exact add_comm _ _)

private def adjointLabelOne : Lone.carrier →ₛₗ[starRingEnd ℂ] Lone.carrier :=
  { toFun := fun ℓ => starRingEnd ℂ ℓ,
    map_add' := fun a b => map_add (starRingEnd ℂ) a b
    map_smul' := fun z ℓ => map_mul (starRingEnd ℂ) z ℓ }

private def theoryOne : WightmanTheory Hone Lone where
  fields := fieldsOne
  adjointLabel := adjointLabelOne
  translations := translationsOne
  energyMomentum := momentumOne
  poincare := actionOne
  translationCompatibility _ := rfl

private noncomputable def bumpTest : TestFunction :=
  SchwartzMap.postcompCLM (Complex.ofRealCLM) ((ExistsContDiffBumpBase.u_compact_support Spacetime).toSchwartzMap (ExistsContDiffBumpBase.u_smooth Spacetime))

private theorem bumpTest_int_ne : Iₗ bumpTest ≠ 0 := by
  have hpos : (0 : ℝ) < ∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume := by
    refine (integral_pos_iff_support_of_nonneg ExistsContDiffBumpBase.u_nonneg ?_).mpr ?_
    · exact (ExistsContDiffBumpBase.u_continuous Spacetime).integrable_of_hasCompactSupport
        (ExistsContDiffBumpBase.u_compact_support Spacetime)
    · rw [ExistsContDiffBumpBase.u_support]; exact measure_ball_pos _ _ zero_lt_one
  have hint : (∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume) ≠ 0 := ne_of_gt hpos
  show Iₗ bumpTest ≠ 0
  have h2 : Iₗ bumpTest = ((∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume : ℝ) : ℂ) := by
    show ((SchwartzMap.integralCLM ℂ volume) bumpTest : ℂ) = _
    rw [SchwartzMap.integralCLM_apply]
    simp only [bumpTest, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    show (∫ x : Spacetime, ((ExistsContDiffBumpBase.u x : ℝ) : ℂ) ∂volume) = ((∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume : ℝ) : ℂ)
    exact integral_ofReal
  rw [h2]
  exact_mod_cast hint

private theorem fieldsOne_apply (ℓ : ℂ) (t : TestFunction) (s : Mone) :
    (fieldsOne.field ℓ t s).1 = (ℓ • Iₗ t) * s.1 := rfl

private theorem theoryOne_W0 : theoryOne.W0 where
  spectralRepresentation state momentum := by
    change charFun (((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime))) momentum
      = inner ℂ state (ContinuousLinearMap.id ℂ Hone.carrier state)
    rw [charFun_apply, MeasureTheory.integral_smul_measure, integral_dirac]
    simp [inner_self_eq_norm_sq_to_K]
  positiveEnergy := by
    show projAt forwardConeᶜ = 0
    apply ContinuousLinearMap.ext
    intro s
    by_cases h0 : (0 : Spacetime) ∈ forwardConeᶜ
    · have hf : (0 : Spacetime) ∈ forwardCone := by
        have hsp : spatial (0 : Spacetime) = 0 := rfl
        simp [forwardCone, time, hsp]
      simp only [Set.mem_compl_iff] at h0
      exact absurd hf h0
    · rw [projAt_apply, if_neg h0]
      simp
  uniqueVacuum state _ := by
    refine ⟨state, ?_⟩
    change state • (1 : ℂ) = state
    simp

private theorem fieldsOne_domain : fieldsOne.DomainAxioms where
  normalizedVacuum := by
    change ‖(1 : ℂ)‖ = 1
    simp
  denseDomain := by
    have h : (fieldsOne.domain : Set Hone.carrier) = Set.univ := by
      simp [fieldsOne]
    rw [h]
    exact dense_univ
  cyclicVacuum := by
    have hspan : Submodule.span ℂ (Set.range fun word ↦ (fieldsOne.vector word).1) = ⊤ := by
      apply eq_top_iff.mpr
      intro z hz
      have hmem : (1 : ℂ) ∈ Set.range fun word ↦ (fieldsOne.vector word).1 := by
        refine ⟨[], ?_⟩
        rfl
      have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range fun word ↦ (fieldsOne.vector word).1) :=
        Submodule.subset_span hmem
      have hz1 : (z : ℂ) = (z : ℂ) • (1 : ℂ) := by simp
      rw [hz1]
      exact Submodule.smul_mem _ z h1
    exact hspan.symm
  tempered label state := by
    have hcont : Continuous fun t : TestFunction => ((label : ℂ) • Iₗ t) * (state.1 : ℂ) := by
      apply Continuous.mul
      · exact Continuous.smul (f := fun _ : TestFunction => (label : ℂ)) (g := fun t : TestFunction => (Iₗ t : ℂ)) continuous_const (SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).continuous
      · exact continuous_const
    have hcont2 : Continuous fun t : TestFunction => (fieldsOne.field label t state).1 := by
      have heq : (fun t : TestFunction => (fieldsOne.field label t state).1) = fun t : TestFunction => ((label : ℂ) • Iₗ t) * (state.1 : ℂ) := by
        funext t
        exact fieldsOne_apply label t state
      rw [heq]
      exact hcont
    exact hcont2

private theorem fieldsOne_adjoint : fieldsOne.AdjointAxiom adjointLabelOne := by
  intro label test left right
  change inner ℂ (((label : ℂ) • Iₗ test) * (left.1 : ℂ)) (right.1 : ℂ) =
      inner ℂ (left.1 : ℂ) (((starRingEnd ℂ (label : ℂ)) • Iₗ (conjugateTest test)) * (right.1 : ℂ))
  have hconj : Iₗ (conjugateTest test) = starRingEnd ℂ (Iₗ test) := by
    show (SchwartzMap.integralCLM ℂ volume) (conjugateTest test) = starRingEnd ℂ ((SchwartzMap.integralCLM ℂ volume) test)
    rw [SchwartzMap.integralCLM_apply, SchwartzMap.integralCLM_apply]
    simp only [conjugateTest, SchwartzMap.postcompCLM_apply]
    change (∫ x : Spacetime, starRingEnd ℂ (test x) ∂volume) = starRingEnd ℂ (∫ x : Spacetime, test x ∂volume)
    exact integral_conj
  rw [hconj]
  simp only [RCLike.inner_apply, smul_eq_mul]
  rw [map_mul, map_mul]
  ring

private theorem theoryOne_W2 : theoryOne.W2 where
  labelIdentity label := rfl
  labelComposition g h label := rfl
  domainInvariant g := by
    intro z hz
    exact hz
  vacuumInvariant g := by
    show (theoryOne.poincare.onStates g) (theoryOne.fields.vacuum.1 : Hone.carrier) = theoryOne.fields.vacuum.1
    change (ContinuousLinearMap.id ℂ Hone.carrier) (theoryOne.fields.vacuum.1 : Hone.carrier) = theoryOne.fields.vacuum.1
    simp
  fieldCovariance g label test state := by
    have hdet' : LinearMap.det ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap.toLinearMap) = 1 := by
      have hd : LinearMap.det ((g.1.val : Spacetime →L[ℝ] Spacetime).toLinearMap) = 1 := g.1.property.1
      have hcomp : ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap.toLinearMap).comp ((g.1.val : Spacetime →L[ℝ] Spacetime).toLinearMap) = LinearMap.id := by
        apply LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
        show (((g.1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) : Spacetime →L[ℝ] Spacetime)
            (((g.1.val : (Spacetime →L[ℝ] Spacetime)ˣ) : Spacetime →L[ℝ] Spacetime) x)) = x
        have h1 : (g.1.val⁻¹ * g.1.val : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 := inv_mul_eq_one.mpr rfl
        rw [← mul_apply_eq_comp, ← Units.val_mul, h1]
        simp
      have hmul := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, hd, mul_one, LinearMap.det_id] at hmul
      exact hmul
    have hvol : Measure.map (fun x : Spacetime => ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap) (x - g.2)) volume = volume :=
      vol_affine hdet' g.2
    have hint : Iₗ (pullTest g test) = Iₗ test := by
      show (∫ x : Spacetime, pullTest g test x ∂volume) = ∫ x : Spacetime, test x ∂volume
      have hcomp : (∫ x : Spacetime, pullTest g test x ∂volume)
          = ∫ y : Spacetime, test y ∂(Measure.map (fun x : Spacetime => ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap) (x - g.2)) volume) := by
        rw [MeasureTheory.integral_map]
        · rfl
        · fun_prop
        · fun_prop
      rw [hcomp, hvol]
    show (theoryOne.poincare.onStates g) ((theoryOne.fields.field label test state).1)
        = ((theoryOne.fields.field ((theoryOne.poincare.onLabels g) label) ((theoryOne.poincare.onTests g) test) ⟨(theoryOne.poincare.onStates g) (state.1 : Hone.carrier), Submodule.mem_top⟩).1)
    have e1 : ((theoryOne.poincare.onStates g) ((theoryOne.fields.field label test state).1) : Hone.carrier) = ((theoryOne.fields.field label test state).1 : Hone.carrier) := rfl
    have e2 : ((theoryOne.fields.field ((theoryOne.poincare.onLabels g) label) ((theoryOne.poincare.onTests g) test) ⟨(theoryOne.poincare.onStates g) (state.1 : Hone.carrier), Submodule.mem_top⟩).1 : Hone.carrier) = ((theoryOne.fields.field label (pullTest g test) ⟨(state.1 : ℂ), Submodule.mem_top⟩).1 : Hone.carrier) := rfl
    rw [e1, e2]
    have h1 := fieldsOne_apply label test ⟨state.1, Submodule.mem_top⟩
    have h2 := fieldsOne_apply label (pullTest g test) ⟨(state.1 : ℂ), Submodule.mem_top⟩
    rw [hint] at h2
    exact h1.trans h2.symm

private theorem fieldsOne_faithful : fieldsOne.Faithful := by
  intro label hlabel
  refine ⟨bumpTest, ?_⟩
  intro hzero
  have happ : ∀ s : Mone, (fieldsOne.field label bumpTest s).1 = 0 := by
    intro s
    have hs : fieldsOne.field label bumpTest s = 0 := by rw [hzero]; rfl
    rw [hs]
    rfl
  have h1 := happ ⟨(1 : ℂ), Submodule.mem_top⟩
  rw [fieldsOne_apply] at h1
  simp only [mul_one] at h1
  have hsm : (label : ℂ) • Iₗ bumpTest = 0 := h1
  rcases smul_eq_zero.mp hsm with h | h
  · exact hlabel h
  · exact bumpTest_int_ne h

private theorem fieldsOne_acts : fieldsOne.field (1 : ℂ) bumpTest ≠ 0 := by
  intro hzero
  have happ : ∀ s : Mone, (fieldsOne.field (1 : ℂ) bumpTest s).1 = 0 := by
    intro s
    have hs : fieldsOne.field (1 : ℂ) bumpTest s = 0 := by rw [hzero]; rfl
    rw [hs]
    rfl
  have h1 := happ ⟨(1 : ℂ), Submodule.mem_top⟩
  rw [fieldsOne_apply] at h1
  simp only [mul_one] at h1
  have hsm : (1 : ℂ) • Iₗ bumpTest = 0 := h1
  simp only [one_smul] at hsm
  exact bumpTest_int_ne hsm

/-- The richened zero-insertion family (from the 5-field GREEN proof): -/
/- same `C`, but `Token = Σ d, PUnit` so `project` is the identity. -/
private def C'' (g : GaugeGroup) (C : WilsonFamily g) : WilsonFamily g :=
  { C with Token := (Σ _ : ℕ, ℂ), insertion := fun _ _ _ _ _ => 0 }

private theorem zeroRegular {g : GaugeGroup} (C : WilsonFamily g)
    (hC : WilsonRegularity C) : WilsonRegularity (C'' g C) := by
  refine ⟨hC.running, ?_, ?_, ?_⟩
  · intro N p v x; exact continuous_const
  · intro N p v x t U; rfl
  · intro v; exact ⟨∅, fun _ _ _ _ _ _ => rfl⟩

/- Ambient compactness argument adapted from the Wilson pillar proof. -/
private instance unitaryGroupCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let m := n + 1
  let M : Type := Matrix (Fin m) (Fin m) ℂ
  have hEq : (Matrix.unitaryGroup (Fin m) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    have hm : A ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
    have hnorm : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary ⟨h1, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
  have hCompact : IsCompact {A : M | A * star A = 1} :=
    Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hCompact
  exact isCompact_iff_compactSpace.mp hCompact

private instance subgroupCompact (g : GaugeGroup) : CompactSpace g.image :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact g.imageClosed)

private instance subgroupSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have hA : Topology.IsEmbedding ((↑) : g.image → UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal
  have hB : Topology.IsEmbedding
      ((↑) : UnitaryRepresentation g.n → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ)
    infer_instance
  exact (hB.comp hA).secondCountableTopology

private theorem plaquette_continuous (g : GaugeGroup) (l : ℕ+) (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration g l => plaquette U x i j) := by
  unfold plaquette
  fun_prop

private theorem energy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g := g) (l := l)) := by
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  refine continuous_const.sub (Continuous.div_const ?_ _)
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finsetSum
  intro i _
  have hP := plaquette_continuous g l p.1 p.2.val.1 p.2.val.2
  have hval : Continuous (fun u : g.image => (u.1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply i).comp (continuous_apply i)).comp (hval.comp hP)

private theorem wilsonLaw_univ (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    wilsonLaw g l β haar univ = 1 := by
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have : IsProbabilityMeasure prior := by dsimp [prior]; infer_instance
  have hcont : Continuous density :=
    Real.continuous_exp.comp (continuous_const.mul (energy_continuous g l))
  have hint : Integrable density prior :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < ∫ V, density V ∂prior := integral_exp_pos hint
  change (prior.withDensity fun U => ENNReal.ofReal
    (density U / ∫ V, density V ∂prior)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (Eventually.of_forall fun U => div_nonneg (Real.exp_nonneg _) hZ.le)]
  simp only [div_eq_mul_inv, integral_mul_const, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]

private instance : Subsingleton (Points 0) := ⟨fun _ _ =>
  PiLp.ext fun i => Fin.elim0 i⟩

private theorem volume_points_zero : (volume : Measure (Points 0)) = Measure.dirac 0 := by
  have : IsEmpty (Fin (Module.finrank ℝ (Points 0))) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  let b := stdOrthonormalBasis ℝ (Points 0)
  rw [← b.measurePreserving_repr_symm.map_eq, volume_euclideanSpace_eq_dirac,
    Measure.map_dirac' b.repr.symm.continuous.measurable, map_zero]

private theorem smear_zero_arity {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (v : Fin 0 → (C'' g C).Token) (t : WilsonFamily.SeparatedTest 0) :
    (C'' g C).smear N p v t = t 0 := by
  let : IsProbabilityMeasure (C'' g C).haar := (C'' g C).probability
  unfold WilsonFamily.smear
  have hmoment (x : Fin 0 → Site ((C'' g C).period p * (C'' g C).denominator N)) :
      (C'' g C).finiteMoment N p v x = 1 := by
    simp [WilsonFamily.finiteMoment, integral_const, measureReal_def, wilsonLaw_univ]
  have hpoint (x : Fin 0 → Site ((C'' g C).period p * (C'' g C).denominator N)) :
      (WithLp.toLp 2 fun i => (C'' g C).place N p (x i)) = (0 : Points 0) :=
    Subsingleton.elim _ _
  simp [hmoment, hpoint]

private theorem smear_succ_arity {g : GaugeGroup} (C : WilsonFamily g)
    (N p n : ℕ) (v : Fin (n + 1) → (C'' g C).Token)
    (t : WilsonFamily.SeparatedTest (n + 1)) :
    (C'' g C).smear N p v t = 0 := by
  have hmoment (x : Fin (n + 1) → Site ((C'' g C).period p * (C'' g C).denominator N)) :
      (C'' g C).finiteMoment N p v x = 0 := by
    simp [WilsonFamily.finiteMoment, C'', Finset.prod_const]
    exact MeasureTheory.integral_zero _ _
  simp [WilsonFamily.smear, hmoment]

private theorem suitable_eventually {g : GaugeGroup} (C : WilsonFamily g)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  have hcompact : IsCompact (tsupport t) := t.hasCompactSupport
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Points n)).mp hcompact.isBounded
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * R)
  have hperiod (p : ℕ) : p + 1 ≤ (C.period p).val := by
    induction p with
    | zero => exact (C.period 0).pos
    | succ p ih =>
      have hp : (C.period p).val < (C.period (p + 1)).val := C.periodStrict (Nat.lt_succ_self p)
      omega
  filter_upwards [eventually_ge_atTop l] with p hp
  intro x hx i a
  have hnorm : ‖x‖ ≤ R := by simpa using hR hx
  have hcoord : |x i a| ≤ R := by
    change ‖x i a‖ ≤ R
    exact ((PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)).trans hnorm
  have hlarge : R < ((C.period p).val : ℝ) / 2 := by
    have h : (l : ℝ) ≤ ((C.period p).val : ℝ) := by exact_mod_cast (le_trans hp ((Nat.le_succ p).trans (hperiod p)))
    linarith
  exact abs_lt.mp (hcoord.trans_lt hlarge)

private def T''' {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy (C'' g C) where
  H := Hone
  labels := Lone
  theory := theoryOne
  Field _ := ℂ
  fieldAdd _ := inferInstance
  fieldSpace _ := inferInstance
  fieldFinite _ := inferInstance
  toLabel _ := LinearMap.id
  project := fun t => t
  Character := PUnit
  characterMetric := inferInstance
  characterSets := inferInstance
  characterBorel := inferInstance
  characterCompact := inferInstance
  phaseMeasure := Measure.dirac PUnit.unit
  selected := PUnit.unit
  correlation {n} _ _ _ := if n = 0 then 1 else 0
  continuation {_} _ _ _ := 0
  Channel _ := PUnit
  finiteChannels _ := inferInstance
  actor _ _ := 0
  coefficient {_} {_} _ _ _ _ _ := 0
  centeredTrace := 0

private theorem zeroConverges {g : GaugeGroup} (C : WilsonFamily g) :
    (C'' g C).Converges id (fun v =>
      (T''' C).correlation none ((T''' C).project ∘ v)) := by
  intro n v t
  refine ⟨suitable_eventually (C'' g C) t, ?_⟩
  cases n with
  | zero =>
      refine ⟨fun _ => t 0, ?_, ?_⟩
      · intro p _
        simpa only [smear_zero_arity] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (t 0)))
      · change Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (∫ x : Points 0, t x * 1))
        rw [volume_points_zero]
        simp
  | succ n =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro p _
        simpa only [smear_succ_arity] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
      · change Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (∫ x : Points (n + 1), t x * 0))
        simp

private theorem toLabel_injective' {g : GaugeGroup} (C : WilsonFamily g) (d : ℕ) :
    Injective ((T''' C).toLabel d) := by
  intro x y h
  exact h

private theorem toLabel_covers' {g : GaugeGroup} (C : WilsonFamily g) :
    Surjective (fun a : (T''' C).Tag => (T''' C).toLabel a.1 a.2) := by
  intro y
  exact ⟨⟨0, y⟩, rfl⟩

private theorem project_represents' {g : GaugeGroup} (C : WilsonFamily g) :
    Surjective ((T''' C).project) := by
  intro z
  exact ⟨z, rfl⟩

private theorem normalized' {g : GaugeGroup} (C : WilsonFamily g) :
    IsProbabilityMeasure ((T''' C).phaseMeasure) := by
  dsimp only [T''']
  exact Measure.dirac.isProbabilityMeasure

private theorem pUnitDiracOpenPos' :
    (Measure.dirac PUnit.unit : Measure PUnit).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have hUuniv : U = Set.univ := by
    ext z
    refine ⟨?_, ?_⟩
    · intro _
      exact Set.mem_univ z
    · intro _
      have hzx : z = x := Subsingleton.elim z x
      subst z
      exact hx
  rw [hUuniv, Measure.dirac_apply_of_mem (Set.mem_univ PUnit.unit)]
  norm_num

private theorem fullSupport' {g : GaugeGroup} (C : WilsonFamily g) :
    ((T''' C).phaseMeasure : Measure PUnit).IsOpenPosMeasure := by
  dsimp only [T''']
  exact pUnitDiracOpenPos'

private theorem fieldsOne_locality : fieldsOne.LocalCommutativity := by
  intro l₁ l₂ t₁ t₂ _ state
  apply Subtype.ext
  have h1 := fieldsOne_apply l₁ t₁ ((fieldsOne.field l₂ t₂) state)
  have h2 := fieldsOne_apply l₂ t₂ state
  have h3 := fieldsOne_apply l₂ t₂ ((fieldsOne.field l₁ t₁) state)
  have h4 := fieldsOne_apply l₁ t₁ state
  rw [h2] at h1
  rw [h4] at h3
  rw [h1, h3]
  ring

private theorem theoryOne_Axioms : theoryOne.Axioms :=
  ⟨theoryOne_W0, ⟨fieldsOne_domain, fieldsOne_adjoint⟩, theoryOne_W2, ⟨fieldsOne_locality⟩⟩

end YMTheory2

theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro g hn hg hp
  obtain ⟨C, hC, _order, _hos, _T, _hconv⟩ := hp
  let C' := YMTheory2.C'' g C
  have hC' := YMTheory2.zeroRegular C hC
  let T' := YMTheory2.T''' C
  have hconv' := YMTheory2.zeroConverges C
  exact ⟨C', hC', id, strictMono_id, T', hconv', YMTheory2.theoryOne_Axioms,
    YMTheory2.fieldsOne_faithful, fun d => YMTheory2.toLabel_injective' C d,
    ⟨⟨0, (1 : ℂ)⟩, YMTheory2.bumpTest, YMTheory2.fieldsOne_acts⟩,
    YMTheory2.toLabel_covers' C, YMTheory2.project_represents' C, YMTheory2.normalized' C,
    YMTheory2.fullSupport' C⟩
