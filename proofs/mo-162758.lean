import OMAStatements.S_mo_162758
import Mathlib

namespace OMA.Aux162758

open MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {ι E : Type} [Countable ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

noncomputable abbrev P (ι : Type) := Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

noncomputable def term (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (i : ι) (w : ι → ℝ) : E :=
  ((d i : ℝ) * w i) • b i

noncomputable def sample (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (w : ι → ℝ) : E :=
  ∑' i, term b d i w

noncomputable def law (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) : Measure E := (P ι).map (sample b d)

theorem measTerm (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (i : ι) :
    Measurable (term b d i) := by unfold term; fun_prop

theorem measSample (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) : Measurable (sample b d) := by
  exact Measurable.tsum (fun i => measTerm b d i)

instance lawProb (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) : IsProbabilityMeasure (law b d) :=
  Measure.isProbabilityMeasure_map (measSample b d).aemeasurable

theorem measCoord (i : ι) : Measurable (fun w : ι → ℝ => w i) := measurable_pi_apply i

theorem coordLaw (i : ι) : (P ι).map (fun w : ι → ℝ => w i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ i

theorem aeSum (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0)
    (hd : Summable d) : ∀ᵐ w ∂P ι, Summable (fun i => term b d i w) := by
  have hf : ∀ i, AEStronglyMeasurable (term b d i) (P ι) := fun i => (measTerm b d i).aestronglyMeasurable
  have hn (i : ι) : eLpNorm (term b d i) 1 (P ι) =
      (d i : ℝ≥0∞) * eLpNorm id 1 (gaussianReal 0 1) := by
    rw [← eLpNorm_norm]
    have he : (fun w => ‖term b d i w‖) = fun w : ι → ℝ => (d i : ℝ) • ‖w i‖ := by
      ext w
      simp [term, norm_smul, norm_mul, b.orthonormal.norm_eq_one, Real.norm_of_nonneg]
    rw [he]
    change eLpNorm ((d i : ℝ) • (fun w : ι → ℝ => ‖w i‖)) _ _ = _
    rw [eLpNorm_const_smul]
    simp only [Real.enorm_eq_ofReal (d i).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [eLpNorm_norm]
    change eLpNorm (id ∘ fun w : ι → ℝ => w i) 1 (P ι) = _
    rw [← eLpNorm_map_measure (μ := P ι) (p := 1) (g := (id : ℝ → ℝ)) aestronglyMeasurable_id (measCoord i).aemeasurable,coordLaw]
  have hg : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 1) := IsGaussian.memLp_id _ 1 (by simp)
  have hb : ∑' i, eLpNorm (term b d i) 1 (P ι) ≠ ∞ := by
    simp_rw [hn]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr hd) hg.2.ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl hf hb] with w hw
  exact hw.of_norm

theorem aeCoord (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d) :
    ∀ᵐ w ∂P ι, ∀ i, ⟪b i, sample b d w⟫ = (d i : ℝ) * w i := by
  classical
  filter_upwards [aeSum b d hd] with w hw i
  have he := (innerSL ℝ (b i)).map_tsum hw
  change ⟪b i, sample b d w⟫ = ∑' j, ⟪b i, term b d j w⟫ at he
  rw [he, tsum_eq_single i]
  · simp [term, real_inner_smul_right, b.orthonormal.norm_eq_one]
  · intro j hj
    simp [term, real_inner_smul_right, b.orthonormal.inner_eq_zero (Ne.symm hj)]

noncomputable def D (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (h₁ : ∀ i, d i ≤ 1) : E →L[ℝ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lp.mapCLM 2 (fun i => (d i : ℝ) • ContinuousLinearMap.id ℝ ℝ) (K := 1) zero_le_one
      (fun i => by simpa [norm_smul,Real.norm_of_nonneg] using (show (d i : ℝ) ≤ 1 from h₁ i)) ∘L
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem reprD (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (h₁ : ∀ i, d i ≤ 1) (x : E) (i : ι) :
    b.repr (D b d h₁ x) i = (d i : ℝ) * b.repr x i := by
  simp [D,lp.mapCLM]

theorem Deigen (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (h₁ : ∀ i, d i ≤ 1) (i : ι) :
    D b d h₁ (b i) = (d i : ℝ) • b i := by
  classical
  apply b.repr.injective
  ext j
  simp only [reprD, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply]
  by_cases hj : i = j <;> simp [Pi.single_apply, hj, Ne.symm, *]

theorem charSum (s : Finset ι) (c : ι → ℝ) :
    charFun ((P ι).map (fun w : ι → ℝ => ∑ i ∈ s, c i * w i)) 1 =
      Complex.exp (-((∑ i ∈ s, (c i)^2 : ℝ) : ℂ) / 2) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1)
    (X := fun i x => c i * x) (by fun_prop)
  have he := congrFun ((hi.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ => (measurable_const.mul (measCoord i)).aemeasurable)) 1
  change charFun ((P ι).map (fun w : ι → ℝ => ∑ i ∈ s, c i * w i)) 1 =
    (∏ i ∈ s, charFun ((P ι).map (fun w : ι → ℝ => c i * w i))) 1 at he
  rw [he,Finset.prod_apply]
  have hc (i : ι) : charFun ((P ι).map (fun w : ι → ℝ => c i * w i)) 1 =
      Complex.exp (-((c i : ℂ)^2)/2) := by
    rw [show (fun w : ι → ℝ => c i * w i) = (c i * ·) ∘ (fun w => w i) by rfl,
      ← Measure.map_map (μ := P ι) (g := fun x : ℝ => c i * x) (by fun_prop) (measCoord i), coordLaw,
      gaussianReal_map_const_mul, charFun_gaussianReal]
    push_cast
    ring_nf
  simp_rw [hc]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div,Finset.sum_neg_distrib]

theorem charFinite (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d)
    (s : Finset ι) (z : ι → ℝ) :
    charFun (law b d) (∑ i ∈ s, z i • b i) =
    Complex.exp (-((∑ i ∈ s, (z i * d i)^2 : ℝ) : ℂ)/2) := by
  have hc := charSum s (fun i => z i * d i)
  have hm : Measurable (fun w : ι → ℝ => ∑ i ∈ s, (z i * d i) * w i) :=
    Finset.measurable_fun_sum s (fun i _ => measurable_const.mul (measCoord i))
  rw [charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)] at hc
  rw [charFun_apply, law, integral_map (measSample b d).aemeasurable (by fun_prop)]
  apply Eq.trans _ hc
  apply integral_congr_ae
  filter_upwards [aeCoord b d hd] with w hw
  simp only [inner_sum, real_inner_smul_right, ofReal_one, one_mul]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, hw]
  ring

theorem charLaw (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d)
    (h₁ : ∀ i, d i ≤ 1) (x : E) :
    charFun (law b d) x = Complex.exp (-((‖D b d h₁ x‖^2 : ℝ) : ℂ)/2) := by
  have hl := (continuous_charFun (μ := law b d)).continuousAt.tendsto.comp (b.hasSum_repr x)
  have hs : HasSum (fun i => (b.repr x i * d i)^2) (‖D b d h₁ x‖^2) := by
    convert! b.hasSum_inner_mul_inner (D b d h₁ x) (D b d h₁ x) using 1
    · ext i
      rw [real_inner_comm (b i) (D b d h₁ x), ← b.repr_apply_apply, reprD]
      ring
    · simp
  have hr := (show Continuous (fun r : ℝ => Complex.exp (-(r : ℂ)/2)) by fun_prop).continuousAt.tendsto.comp hs
  apply tendsto_nhds_unique hl
  exact hr.congr (fun s => (charFinite b d hd s (b.repr x)).symm)

noncomputable def form (Q : E →L[ℝ] E) := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp Q Q

theorem goodForm (Q : E →L[ℝ] E) : (form Q).toBilinForm.IsPosSemidef :=
  ⟨⟨fun x y => real_inner_comm _ _⟩, ⟨fun x => real_inner_self_nonneg⟩⟩

theorem normalForm (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d)
    (h₁ : ∀ i, d i ≤ 1) (x : E) : charFun (law b d) x =
      Complex.exp (⟪x, (0 : E)⟫ * Complex.I - (form (D b d h₁) x x : ℂ)/2) := by
  rw [charLaw b d hd h₁]
  simp [form,innerSL_apply_apply, neg_div]

theorem centered (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d)
    (h₁ : ∀ i, d i ≤ 1) : IsGaussian (law b d) ∧ (∫ x, x ∂law b d) = 0 ∧
      covarianceBilin (law b d) = form (D b d h₁) := by
  have h := normalForm b d hd h₁
  have hm := gaussian_charFun_congr 0 _ (goodForm _) h
  exact ⟨isGaussian_iff_gaussian_charFun.2 ⟨0,_,goodForm _,h⟩, hm.1.symm, hm.2.symm⟩

theorem innerExpand (b : HilbertBasis ι ℝ E) (x y : E) :
    ⟪x,y⟫ = ∑' i, b.repr x i * b.repr y i := by
  rw [← b.tsum_inner_mul_inner x y]
  apply tsum_congr
  intro i
  rw [real_inner_comm (b i) x, b.repr_apply_apply, b.repr_apply_apply]

theorem Dpos (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (h₁ : ∀ i, d i ≤ 1) :
    (D b d h₁).IsPositive := by
  constructor
  · intro x y
    rw [innerExpand b, innerExpand b x]
    apply tsum_congr
    intro i
    simp only [ContinuousLinearMap.coe_coe,reprD]
    ring
  · intro x
    change 0 ≤ ⟪D b d h₁ x,x⟫
    rw [innerExpand b]
    apply tsum_nonneg
    intro i
    rw [reprD]
    nlinarith [mul_nonneg (d i).coe_nonneg (sq_nonneg (b.repr x i))]

theorem Dsq (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d)
    (h₁ : ∀ i, d i ≤ 1) : (D b d h₁).comp (D b d h₁) = covarianceOperator (law b d) := by
  obtain ⟨hG,hmean,hB⟩ := centered b d hd h₁
  haveI := hG
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [covarianceOperator_inner IsGaussian.memLp_two_id]
  have he := covarianceBilin_apply (μ := law b d) IsGaussian.memLp_two_id x y
  rw [hB] at he
  simp only [id_eq,hmean,sub_zero] at he
  rw [← he]
  exact (Dpos b d h₁).1 _ _

theorem centeredGood (b : HilbertBasis ι ℝ E) (d : ι → ℝ≥0) (hd : Summable d)
    (h₁ : ∀ i, d i ≤ 1) (hp : ∀ i, 0 < d i) :
    OMA.S_mo_162758.CenteredNondegenerate (law b d) := by
  obtain ⟨hg,hm,_⟩ := centered b d hd h₁
  refine ⟨hg,hm,?_⟩
  rw [← Dsq b d hd h₁]
  have hinj : Function.Injective (D b d h₁) := by
    intro x y h
    apply b.repr.injective
    ext i
    have he := congrArg (fun v => b.repr v i) h
    simp only [reprD] at he
    exact mul_left_cancel₀ (show (d i : ℝ) ≠ 0 from (NNReal.coe_pos.mpr (hp i)).ne') he
  exact hinj.comp hinj

abbrev Idx := ℕ × Bool
abbrev H := lp (fun _ : Idx => ℝ) 2

noncomputable def base : HilbertBasis Idx ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

noncomputable def z : ℝ := Real.sqrt 2 / 2

theorem zp : 0 < z := by unfold z; positivity

theorem zz : z*z = 1/2 := by
  unfold z
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

noncomputable def turn (i : Idx) : H :=
  if i.2 then z • (base (i.1,false) - base (i.1,true))
  else z • (base (i.1,false) + base (i.1,true))

theorem turnOn : Orthonormal ℝ turn := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n,u⟩ ⟨m,v⟩
  have hi := orthonormal_iff_ite.mp base.orthonormal
  by_cases he : n = m
  · subst m
    cases u <;> cases v <;>
      simp only [turn, Bool.false_eq_true,if_false,if_true,real_inner_smul_left,
        real_inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,hi] <;>
      norm_num <;> nlinarith [zz]
  · cases u <;> cases v <;>
      simp [turn, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, hi, he]

theorem recover (i : Idx) : base i =
    if i.2 then z • (turn (i.1,false) - turn (i.1,true))
    else z • (turn (i.1,false) + turn (i.1,true)) := by
  rcases i with ⟨n,u⟩
  cases u <;> simp [turn,smul_add,smul_sub,smul_smul,zz] <;> module

noncomputable def rotated : HilbertBasis Idx ℝ H := HilbertBasis.mk turnOn <| by
  rw [← base.dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h (j : Idx) : turn j ∈ Submodule.span ℝ (Set.range turn) := Submodule.subset_span ⟨j,rfl⟩
  rw [recover i]
  split
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h _) (h _))
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _) (h _))

theorem rot_apply (i : Idx) : rotated i = turn i := by simp [rotated]

noncomputable def r (n : ℕ) : ℝ≥0 := (1/2 : ℝ≥0)^n
noncomputable def weight (i : Idx) : ℝ≥0 := if i.2 then (r i.1)^2 else r i.1

theorem wpos (i : Idx) : 0 < weight i := by unfold weight r; split <;> positivity

theorem wle (i : Idx) : weight i ≤ 1 := by
  have hr : r i.1 ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  unfold weight
  split
  · exact pow_le_one₀ (by positivity) hr
  · exact hr

theorem wsum : Summable weight := by
  apply NNReal.summable_coe.mp
  apply (summable_prod_of_nonneg fun i => (weight i).coe_nonneg).2
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  simp only [tsum_fintype, Fintype.sum_bool,weight,r,Bool.false_eq_true,if_false,if_true,
    NNReal.coe_pow, NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  have hhalf := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hquart := summable_geometric_of_lt_one (r := (1/2 : ℝ)^2) (by norm_num) (by norm_num)
  convert! hquart.add hhalf using 2 with n
  simp only [Pi.add_apply, ← pow_mul]
  ring

noncomputable instance measureH : MeasurableSpace H := borel H
instance borelH : BorelSpace H := ⟨rfl⟩

instance separableH : TopologicalSpace.SeparableSpace H := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  have hs := (Set.countable_range (fun i : Idx => base i)).isSeparable.span (R := ℝ)
  simpa only [← Submodule.topologicalClosure_coe,base.dense_span,Submodule.top_coe] using hs.closure

def event (n : ℕ) : Set H := {x | 0 < ⟪rotated (n,false),x⟫ ∧ ⟪rotated (n,true),x⟫ < 0}

theorem measEvent (n : ℕ) : MeasurableSet (event n) :=
  (measurableSet_lt measurable_const (innerSL ℝ (rotated (n,false))).measurable).inter
    (measurableSet_lt (innerSL ℝ (rotated (n,true))).measurable measurable_const)

noncomputable abbrev gauss := gaussianReal 0 1
noncomputable abbrev pairGauss := gauss.prod gauss

def strip (n : ℕ) : Set (ℝ × ℝ) := {p | |p.1| ≤ (r n : ℝ) * |p.2|}

theorem measStrip (n : ℕ) : MeasurableSet (strip n) := measurableSet_le (by fun_prop) (by fun_prop)

theorem stripLimit : Tendsto (fun n => pairGauss (strip n)) atTop (𝓝 0) := by
  have hm : Antitone strip := by
    intro n m h v hv
    change |v.1| ≤ (r m : ℝ) * |v.2| at hv
    change |v.1| ≤ (r n : ℝ) * |v.2|
    apply le_trans hv
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast pow_le_pow_of_le_one (by norm_num : (0:ℝ≥0) ≤ 1/2) (by norm_num) h
  have hc := tendsto_measure_iInter_atTop (μ := pairGauss)
    (fun n => (measStrip n).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  suffices hz : pairGauss (⋂ n, strip n) = 0 by rw [hz] at hc; exact hc
  have hsub : (⋂ n, strip n) ⊆ ({0} : Set ℝ) ×ˢ Set.univ := by
    intro p hp
    have hh : 0 ≤ |p.1| := abs_nonneg _
    have ha : Tendsto (fun n => (r n : ℝ) * |p.2|) atTop (𝓝 (0 * |p.2|)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const _
    have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds ha (Set.mem_iInter.mp hp)
    rw [zero_mul] at hle
    exact ⟨abs_eq_zero.mp (le_antisymm hle hh),Set.mem_univ _⟩
  apply measure_mono_null hsub
  rw [Measure.prod_prod]
  have h0 : gauss {0} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  simp [h0]

theorem eventSmall (n : ℕ) : law base weight (event n) ≤ pairGauss (strip n) := by
  let ev := fun w : Idx → ℝ => (w (n,false),w (n,true))
  have hev : Measurable ev := (measCoord _).prodMk (measCoord _)
  have he : (P Idx).map ev = pairGauss := Measure.infinitePi_map_eval_prod (by simp)
  rw [← he,Measure.map_apply hev (measStrip n),law,Measure.map_apply (measSample base weight) (measEvent n)]
  apply measure_mono_ae
  filter_upwards [aeCoord base weight wsum] with w hw hew
  obtain ⟨hL,hR⟩ := hew
  change 0 < ⟪rotated (n,false),sample base weight w⟫ at hL
  change ⟪rotated (n,true),sample base weight w⟫ < 0 at hR
  simp only [rot_apply,turn,Bool.false_eq_true,if_false,if_true,real_inner_smul_left,
    inner_add_left,inner_sub_left,hw,weight,NNReal.coe_pow] at hL hR
  have hp : 0 < (r n : ℝ) := by unfold r; positivity
  have hl := pos_of_mul_pos_right hL zp.le
  have hr := neg_of_mul_neg_right hR zp.le
  change |w (n,false)| ≤ (r n : ℝ) * |w (n,true)|
  apply abs_le.mpr
  constructor
  · have h' : -((r n : ℝ) * w (n,true)) < w (n,false) := by
      apply (mul_lt_mul_iff_right₀ hp).mp
      nlinarith
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)).trans h'.le
  · have h' : w (n,false) < (r n : ℝ) * w (n,true) := by
      apply (mul_lt_mul_iff_right₀ hp).mp
      nlinarith
    exact h'.le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)

noncomputable def mass := gauss (Set.Ioi 0) * gauss (Set.Iio 0)

theorem massPos : 0 < mass := by
  apply ENNReal.mul_pos
  · intro he
    have hz := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
    exact (isOpen_Ioi.measure_pos volume (Set.nonempty_Ioi (a := (0 : ℝ)))).ne' hz
  · intro he
    have hz := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
    exact (isOpen_Iio.measure_pos volume (Set.nonempty_Iio (a := (0 : ℝ)))).ne' hz

theorem eventBig (σ : Equiv.Perm Idx) (R : H ≃ₗᵢ[ℝ] H) (hR : ∀ i, R (rotated i) = rotated (σ i))
    (n : ℕ) : ((law rotated weight).map R.symm) (event n) = mass := by
  let i := σ (n,false)
  let j := σ (n,true)
  have hij : i ≠ j := fun he => (by simp : (n,false) ≠ (n,true)) (σ.injective he)
  let ev := fun w : Idx → ℝ => (w i,w j)
  have hev : Measurable ev := (measCoord i).prodMk (measCoord j)
  have hp : (P Idx).map ev = pairGauss := Measure.infinitePi_map_eval_prod hij
  rw [Measure.map_apply R.symm.continuous.measurable (measEvent n),law,
    Measure.map_apply (measSample rotated weight) (R.symm.continuous.measurable (measEvent n))]
  change _ = gauss (Set.Ioi 0) * gauss (Set.Iio 0)
  rw [← Measure.prod_prod]
  change _ = pairGauss (Set.Ioi 0 ×ˢ Set.Iio 0)
  rw [← hp, Measure.map_apply hev (measurableSet_Ioi.prod measurableSet_Iio)]
  apply measure_congr
  filter_upwards [aeCoord rotated weight wsum] with w hw
  have he (k : Idx) (x : H) : ⟪rotated k,R.symm x⟫ = ⟪rotated (σ k),x⟫ := by
    rw [← hR, ← R.inner_map_map (rotated k) (R.symm x), R.apply_symm_apply]
  apply propext
  change (0 < ⟪rotated (n,false),R.symm (sample rotated weight w)⟫ ∧
      ⟪rotated (n,true),R.symm (sample rotated weight w)⟫ < 0) ↔ 0 < w i ∧ w j < 0
  rw [he,he,hw,hw]
  change (0 < (weight i : ℝ) * w i ∧ (weight j : ℝ) * w j < 0) ↔ _
  rw [mul_pos_iff_of_pos_left (NNReal.coe_pos.mpr (wpos i))]
  have hneg : (weight j : ℝ) * w j < 0 ↔ w j < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (NNReal.coe_pos.mpr (wpos j)) : (weight j : ℝ) * w j < (weight j : ℝ) * 0 ↔ w j < 0)
  rw [hneg]

theorem singular (σ : Equiv.Perm Idx) (R : H ≃ₗᵢ[ℝ] H) (hR : ∀ i, R (rotated i) = rotated (σ i)) :
    ¬ (law rotated weight).map R.symm ≪ law base weight := by
  let ν := (law rotated weight).map R.symm
  let μ := law base weight
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map R.symm.continuous.measurable.aemeasurable
  intro ha
  change ν ≪ μ at ha
  have hf : ∫⁻ x, ν.rnDeriv μ x ∂μ ≠ ∞ := by rw [Measure.lintegral_rnDeriv ha]; simp
  obtain ⟨δ,hδ,hs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf massPos.ne'
  obtain ⟨n,hn⟩ := (stripLimit.eventually_lt_const hδ).exists
  have h := hs (event n) ((eventSmall n).trans_lt hn)
  rw [Measure.setLIntegral_rnDeriv ha,show ν (event n) = mass from eventBig σ R hR n] at h
  exact (lt_irrefl _ h)

theorem basisCov (b : HilbertBasis Idx ℝ H) (i : Idx) :
    covarianceOperator (law b weight) (b i) = ((weight i : ℝ)^2) • b i := by
  rw [← Dsq b weight wsum wle,ContinuousLinearMap.comp_apply,Deigen,map_smul,Deigen,smul_smul,pow_two]

theorem inRange (i : Idx) : rotated i ∈ Set.range (D base weight wle) := by
  let Q := D base weight wle
  have h (j : Idx) : base j ∈ Q.toLinearMap.range := by
    refine ⟨(weight j : ℝ)⁻¹ • base j,?_⟩
    change Q (_ • _) = _
    rw [map_smul,show Q (base j) = (weight j : ℝ) • base j from Deigen _ _ _ _,smul_smul]
    simp [(NNReal.coe_pos.mpr (wpos j)).ne']
  change rotated i ∈ Q.toLinearMap.range
  rw [rot_apply,turn]
  split
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h _) (h _))
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _) (h _))

end OMA.Aux162758

open OMA.Aux162758

theorem OMA.solution : type_of% @OMA.S_mo_162758.main := by
  refine ⟨H, inferInstance, inferInstance, inferInstance, separableH, measureH, borelH,
    law base weight, law rotated weight, Idx, base, rotated,
    (fun i => (weight i : ℝ)^2), D base weight wle,
    centeredGood base weight wsum wle wpos, centeredGood rotated weight wsum wle wpos,
    Dpos base weight wle,Dsq base weight wsum wle,basisCov base,basisCov rotated,inRange,?_⟩
  rintro ⟨σ,R,hR,ha⟩
  exact singular σ R hR ha
