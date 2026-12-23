import OMAStatements.S_mo_400936
import Mathlib

namespace OMAProof400936
open MeasureTheory Set OMA.S_mo_400936
open scoped NNReal ENNReal

lemma integral_fsum {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ}
    (w : Fin k → ℝ≥0) (p : Fin k → X) (f : X → ℝ) :
    ∫ x, f x ∂(∑ i, (w i : ℝ≥0∞) • Measure.dirac (p i)) = ∑ i, (w i : ℝ) * f (p i) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_smul_measure, integral_dirac]
    simp
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma isProb_fsum {X : Type*} [MeasurableSpace X] {k : ℕ}
    (w : Fin k → ℝ≥0) (p : Fin k → X) (hw : ∑ i, w i = 1) :
    IsProbabilityMeasure (∑ i, (w i : ℝ≥0∞) • Measure.dirac (p i)) := by
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofNNReal_finsetSum, hw]; rfl

noncomputable def ρ4 : Measure Triple :=
  ∑ i : Fin 2, (((1:ℝ≥0)/2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (![((3:ℝ≥0), ((0:ℝ≥0), (1:ℝ≥0))),
    ((1:ℝ≥0), ((4:ℝ≥0), (2:ℝ≥0)))] i)

lemma part4 : ∃ ρ : Measure Triple, IsProbabilityMeasure ρ ∧
      0 < cov ρ firstValue firstValue ∧ 0 < cov ρ secondValue secondValue ∧ pearson ρ = 1 ∧
      sharedCov ρ lap < 0 ∧ sharedCov ρ addExp < 0 := by
  refine ⟨ρ4, isProb_fsum _ _ (by rw [Fin.sum_univ_two]; norm_num), ?_⟩
  simp only [pearson, sharedCov, cov, ρ4]
  simp only [integral_fsum]
  simp only [Fin.sum_univ_two, firstValue, secondValue, lap, addExp]
  simp
  have e1 : Real.exp (-3) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
  have e2 : Real.exp (-4) < 1 := by simpa using Real.exp_lt_exp.mpr (show (-4:ℝ) < 0 from by norm_num)
  have e3 : Real.exp (-1 - 4) < Real.exp (-3) := Real.exp_lt_exp.mpr (by norm_num)
  have e4 : Real.exp (-3 - 1) < Real.exp (-1 - 2) := Real.exp_lt_exp.mpr (by norm_num)
  have e5 : Real.exp (-1 - 2) = Real.exp (-3) := by norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num
  · nlinarith [mul_pos (sub_pos.mpr e1) (sub_pos.mpr e2), Real.exp_pos (-2)]
  · rw [e5] at e4 ⊢
    have key := mul_pos (sub_pos.mpr e3) (sub_pos.mpr e4)
    ring_nf at key ⊢
    linarith


noncomputable def μ2 : Measure Pair :=
  ∑ i : Fin 6, (((![1/9, 1/9, 1/9, 2/9, 2/9, 2/9] : Fin 6 → ℝ≥0) i : ℝ≥0) : ℝ≥0∞) •
    Measure.dirac ((![((0:ℝ≥0), (0:ℝ≥0)), ((1:ℝ≥0), (1:ℝ≥0)), ((2:ℝ≥0), (2:ℝ≥0)),
      ((0:ℝ≥0), (1:ℝ≥0)), ((1:ℝ≥0), (2:ℝ≥0)), ((2:ℝ≥0), (0:ℝ≥0))] : Fin 6 → Pair) i)

lemma part2 : ∃ μ : Measure Pair, IsProbabilityMeasure μ ∧ ¬ PQD μ ∧
      ∀ t, pairCov μ (lap t) (lap t) = 0 := by
  refine ⟨μ2, isProb_fsum _ _ (by simp [Fin.sum_univ_succ]; norm_num), ?_, ?_⟩
  · intro h
    have h1 := h 1 0
    simp only [pairCov, cov, μ2] at h1
    simp only [integral_fsum] at h1
    simp [Fin.sum_univ_succ, lowerEvent] at h1
    norm_num at h1
  · intro t
    simp only [pairCov, cov, μ2]
    simp only [integral_fsum]
    simp [Fin.sum_univ_succ, lap]
    have h2 : Real.exp (-((t:ℝ) * 2)) = Real.exp (-(t:ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [h2]
    ring

end OMAProof400936
namespace OMAProof400936b
open MeasureTheory Set OMA.S_mo_400936
open scoped NNReal ENNReal

lemma int_of_bdd {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs]; exact hb ω))

lemma cov_lower {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (U V W : Ω → ℝ) (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (bU : ∀ ω, |U ω| ≤ 1) (bV : ∀ ω, |V ω| ≤ 1) (bW : ∀ ω, |W ω| ≤ 1)
    (hUVW : ∀ ω, |U ω - V ω| ≤ W ω) :
    cov ρ U U + cov ρ V V - ∫ ω, (W ω) ^ 2 ∂ρ ≤ 2 * cov ρ U V := by
  have bprod : ∀ f g : Ω → ℝ, (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) → ∀ ω, |f ω * g ω| ≤ 1 := by
    intro f g hf hg ω
    rw [abs_mul]
    exact mul_le_one₀ (hf ω) (abs_nonneg _) (hg ω)
  have iUU : Integrable (fun ω => U ω * U ω) ρ := int_of_bdd (hU.mul hU) (bprod U U bU bU)
  have iVV : Integrable (fun ω => V ω * V ω) ρ := int_of_bdd (hV.mul hV) (bprod V V bV bV)
  have iUV : Integrable (fun ω => U ω * V ω) ρ := int_of_bdd (hU.mul hV) (bprod U V bU bV)
  have iW : Integrable (fun ω => (W ω) ^ 2) ρ := by
    refine int_of_bdd (hW.pow_const 2) (fun ω => ?_)
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bW ω)
  have hmono : ∫ ω, (U ω - V ω) ^ 2 ∂ρ ≤ ∫ ω, (W ω) ^ 2 ∂ρ := by
    refine integral_mono ?_ iW (fun ω => ?_)
    · have : (fun ω => (U ω - V ω) ^ 2) = fun ω => U ω * U ω - 2 * (U ω * V ω) + V ω * V ω := by
        funext ω; ring
      rw [this]
      exact (iUU.sub (iUV.const_mul 2)).add iVV
    · have h := hUVW ω
      have h0 : 0 ≤ |U ω - V ω| := abs_nonneg _
      calc (U ω - V ω) ^ 2 = |U ω - V ω| ^ 2 := (sq_abs _).symm
        _ ≤ (W ω) ^ 2 := pow_le_pow_left₀ h0 h 2
  have hexp : ∫ ω, (U ω - V ω) ^ 2 ∂ρ =
      ∫ ω, U ω * U ω ∂ρ - 2 * ∫ ω, U ω * V ω ∂ρ + ∫ ω, V ω * V ω ∂ρ := by
    have : (fun ω => (U ω - V ω) ^ 2) = fun ω => U ω * U ω - 2 * (U ω * V ω) + V ω * V ω := by
      funext ω; ring
    rw [this, integral_add ?_ iVV, integral_sub iUU (iUV.const_mul 2), integral_const_mul]
    exact iUU.sub (iUV.const_mul 2)
  unfold cov
  nlinarith [sq_nonneg (∫ ω, U ω ∂ρ - ∫ ω, V ω ∂ρ)]

lemma exp_diff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ min 1 |s - t| := by
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      |Real.exp (-s) - Real.exp (-t)| ≤ min 1 |s - t| := by
    intro s t hs hst
    have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-s) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show -s ≤ 0 by linarith)
    have h3 : 0 < Real.exp (-t) := Real.exp_pos _
    have h4 := Real.add_one_le_exp (-(t - s))
    have h5 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
      rw [← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    refine le_min (by linarith) ?_
    rw [h5]
    have h6 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    nlinarith
  rcases le_total s t with h | h
  · exact key s t hs h
  · rw [abs_sub_comm, abs_sub_comm s t]; exact key t s ht h

lemma lap_bdd (x a : S) : |lap x a| ≤ 1 := by
  unfold lap
  rw [abs_of_pos (Real.exp_pos _)]
  have : 0 ≤ (x:ℝ) * (a:ℝ) := mul_nonneg x.2 a.2
  simpa using Real.exp_le_exp.mpr (show -(x:ℝ) * (a:ℝ) ≤ 0 by linarith)

lemma addExp_bdd (x a : S) : |addExp x a| ≤ 1 := by
  unfold addExp
  rw [abs_of_pos (Real.exp_pos _)]
  have h1 : 0 ≤ (x:ℝ) := x.2
  have h2 : 0 ≤ (a:ℝ) := a.2
  simpa using Real.exp_le_exp.mpr (show -(x:ℝ) - (a:ℝ) ≤ 0 by linarith)

lemma min_bdd (y : ℝ) (hy : 0 ≤ y) : |min 1 y| ≤ 1 := by
  rw [abs_le]; constructor
  · exact le_trans (by norm_num) (le_min zero_le_one hy)
  · exact min_le_left _ _

lemma part3 : ∀ (ρ : Measure Triple) [IsProbabilityMeasure ρ],
      covarianceLower ρ lap (fun x => (x:ℝ)) ≤ 2*sharedCov ρ lap ∧
      covarianceLower ρ addExp (fun _ => 1) ≤ 2*sharedCov ρ addExp := by
  intro ρ _
  constructor
  · unfold covarianceLower sharedCov
    refine cov_lower ρ _ _ _ (by unfold lap; fun_prop) (by unfold lap; fun_prop)
      (by unfold firstValue secondValue; fun_prop) (fun z => lap_bdd _ _) (fun z => lap_bdd _ _)
      (fun z => min_bdd _ (mul_nonneg (NNReal.coe_nonneg z.1) (abs_nonneg _))) (fun z => ?_)
    unfold lap firstValue secondValue
    have := exp_diff (mul_nonneg (NNReal.coe_nonneg z.1) (NNReal.coe_nonneg z.2.1)) (mul_nonneg (NNReal.coe_nonneg z.1) (NNReal.coe_nonneg z.2.2))
    rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg z.1)] at this
    simpa [neg_mul] using this
  · unfold covarianceLower sharedCov
    refine cov_lower ρ _ _ _ (by unfold addExp; fun_prop) (by unfold addExp; fun_prop)
      (by unfold firstValue secondValue; fun_prop) (fun z => addExp_bdd _ _)
      (fun z => addExp_bdd _ _)
      (fun z => min_bdd _ (by simp)) (fun z => ?_)
    unfold addExp firstValue secondValue
    have := exp_diff (add_nonneg (NNReal.coe_nonneg z.1) (NNReal.coe_nonneg z.2.1)) (add_nonneg (NNReal.coe_nonneg z.1) (NNReal.coe_nonneg z.2.2))
    have e : ((z.1:ℝ) + (z.2.1:ℝ)) - ((z.1:ℝ) + (z.2.2:ℝ)) = (z.2.1:ℝ) - (z.2.2:ℝ) := by ring
    have e1 : -(z.1:ℝ) - (z.2.1:ℝ) = -((z.1:ℝ) + (z.2.1:ℝ)) := by ring
    have e2 : -(z.1:ℝ) - (z.2.2:ℝ) = -((z.1:ℝ) + (z.2.2:ℝ)) := by ring
    rw [e] at this
    rw [e1, e2, one_mul]
    exact this

end OMAProof400936b
namespace OMAProof400936c
open MeasureTheory Set OMA.S_mo_400936 OMAProof400936b
open scoped NNReal ENNReal

lemma abs_int_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {f : Ω → ℝ} (hb : ∀ ω, |f ω| ≤ 1) : |∫ ω, f ω ∂ρ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ρ) (C := 1)
    (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hb ω))
  simpa using this

lemma cheb {ν : Measure S} [IsProbabilityMeasure ν] {f g : S → ℝ} (hf : Antitone f)
    (hg : Antitone g) (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
    (∫ x, f x ∂ν) * (∫ x, g x ∂ν) ≤ ∫ x, f x * g x ∂ν := by
  have mf := hf.measurable
  have mg := hg.measurable
  have If : Integrable f ν := int_of_bdd mf bf
  have Ig : Integrable g ν := int_of_bdd mg bg
  have Ifg : Integrable (fun x => f x * g x) ν := int_of_bdd (mf.mul mg) (fun x => by
    rw [abs_mul]; exact mul_le_one₀ (bf x) (abs_nonneg _) (bg x))
  set F := ∫ x, f x ∂ν
  set G := ∫ x, g x ∂ν
  set H := ∫ x, f x * g x ∂ν
  have inner : ∀ x, ∫ y, (f x - f y) * (g x - g y) ∂ν = f x * g x - f x * G - F * g x + H := by
    intro x
    have : (fun y => (f x - f y) * (g x - g y)) =
        fun y => ((f x * g x - f x * g y) - g x * f y) + f y * g y := by funext y; ring
    rw [this, integral_add ?_ Ifg, integral_sub ?_ (If.const_mul (g x)),
      integral_sub (integrable_const _) (Ig.const_mul (f x)), integral_const, integral_const_mul,
      integral_const_mul]
    · simp; ring
    · exact (integrable_const _).sub (Ig.const_mul (f x))
    · exact ((integrable_const _).sub (Ig.const_mul (f x))).sub (If.const_mul (g x))
  have nonneg : ∀ x, 0 ≤ ∫ y, (f x - f y) * (g x - g y) ∂ν := by
    intro x
    refine integral_nonneg (fun y => ?_)
    rcases le_total x y with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
  have tot : 0 ≤ ∫ x, (f x * g x - f x * G - F * g x + H) ∂ν :=
    integral_nonneg (fun x => by rw [← inner x]; exact nonneg x)
  rw [integral_add ?_ (integrable_const _), integral_sub ?_ (Ig.const_mul F),
    integral_sub Ifg (If.mul_const G), integral_const, integral_mul_const, integral_const_mul]
    at tot
  · simp at tot; nlinarith
  · exact Ifg.sub (If.mul_const G)
  · exact (Ifg.sub (If.mul_const G)).sub (Ig.const_mul F)

lemma lap_anti (a : S) : Antitone (fun x : S => lap x a) := by
  intro x y hxy
  unfold lap
  apply Real.exp_le_exp.mpr
  have : (x:ℝ) * a ≤ (y:ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hxy)
    (NNReal.coe_nonneg a)
  linarith

lemma part1a (μ : Measure Pair) [IsProbabilityMeasure μ] :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) lap) ↔
        ∀ t, 0 ≤ pairCov μ (lap t) (lap t) := by
  constructor
  · intro h t
    have := h (Measure.dirac t)
    unfold sharedCov cov at this
    rw [Measure.dirac_prod, integral_map (by fun_prop) (by unfold lap; fun_prop),
      integral_map (by fun_prop) (by unfold lap; fun_prop),
      integral_map (by fun_prop) (by unfold lap; fun_prop)] at this
    exact this
  · intro h ν _
    unfold sharedCov cov
    have i3 : ∀ (G : Triple → ℝ), Measurable G → (∀ z, |G z| ≤ 1) →
        Integrable G (ν.prod μ) := fun G hG hb => int_of_bdd hG hb
    rw [integral_prod _ (i3 _ (by unfold lap; fun_prop) (fun z => by
        rw [abs_mul]; exact mul_le_one₀ (lap_bdd _ _) (abs_nonneg _) (lap_bdd _ _))),
      integral_prod _ (i3 _ (by unfold lap; fun_prop) (fun z => lap_bdd _ _)),
      integral_prod _ (i3 _ (by unfold lap; fun_prop) (fun z => lap_bdd _ _))]
    simp only
    have ip : ∀ x : S, ∀ (G : Pair → ℝ), Measurable G → (∀ p, |G p| ≤ 1) → Integrable G μ :=
      fun x G hG hb => int_of_bdd hG hb
    have fa : Antitone (fun x : S => ∫ p, lap x p.1 ∂μ) := by
      intro x y hxy
      exact integral_mono (ip y _ (by unfold lap; fun_prop) (fun p => lap_bdd _ _))
        (ip x _ (by unfold lap; fun_prop) (fun p => lap_bdd _ _)) (fun p => lap_anti p.1 hxy)
    have ga : Antitone (fun x : S => ∫ p, lap x p.2 ∂μ) := by
      intro x y hxy
      exact integral_mono (ip y _ (by unfold lap; fun_prop) (fun p => lap_bdd _ _))
        (ip x _ (by unfold lap; fun_prop) (fun p => lap_bdd _ _)) (fun p => lap_anti p.2 hxy)
    have bprod : ∀ x : S, ∀ p : Pair, |lap x p.1 * lap x p.2| ≤ 1 := fun x p => by
      rw [abs_mul]; exact mul_le_one₀ (lap_bdd _ _) (abs_nonneg _) (lap_bdd _ _)
    have ha : Antitone (fun x : S => ∫ p, lap x p.1 * lap x p.2 ∂μ) := by
      intro x y hxy
      refine integral_mono (ip y _ (by unfold lap; fun_prop) (fun p => bprod _ _))
        (ip x _ (by unfold lap; fun_prop) (fun p => bprod _ _)) (fun p => ?_)
      exact mul_le_mul (lap_anti p.1 hxy) (lap_anti p.2 hxy) (Real.exp_pos _).le
        (Real.exp_pos _).le
    have hc := cheb (ν := ν) fa ga (fun x => abs_int_le (fun p => lap_bdd _ _))
      (fun x => abs_int_le (fun p => lap_bdd _ _))
    have hm : ∫ x, (∫ p, lap x p.1 ∂μ) * (∫ p, lap x p.2 ∂μ) ∂ν ≤
        ∫ x, ∫ p, lap x p.1 * lap x p.2 ∂μ ∂ν := by
      refine integral_mono (int_of_bdd (fa.measurable.mul ga.measurable) (fun x => ?_))
        (int_of_bdd ha.measurable (fun x => abs_int_le (fun p => bprod _ _))) (fun x => ?_)
      · rw [abs_mul]
        exact mul_le_one₀ (abs_int_le (fun p => lap_bdd _ _)) (abs_nonneg _)
          (abs_int_le (fun p => lap_bdd _ _))
      · have := h x
        unfold pairCov cov at this
        simp only at this
        linarith
    linarith


lemma expneg_anti : Antitone (fun x : S => Real.exp (-(x:ℝ))) := by
  intro x y hxy
  apply Real.exp_le_exp.mpr
  have : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast hxy
  linarith

lemma expneg_bdd (x : S) : |Real.exp (-(x:ℝ))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  have : 0 ≤ (x:ℝ) := NNReal.coe_nonneg x
  simpa using Real.exp_le_exp.mpr (show -(x:ℝ) ≤ 0 by linarith)

lemma part1b (μ : Measure Pair) [IsProbabilityMeasure μ] :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) addExp) ↔
        0 ≤ pairCov μ (lap 1) (lap 1) := by
  constructor
  · intro h
    have := h (Measure.dirac 0)
    unfold sharedCov cov at this
    rw [Measure.dirac_prod, integral_map (by fun_prop) (by unfold addExp; fun_prop),
      integral_map (by fun_prop) (by unfold addExp; fun_prop),
      integral_map (by fun_prop) (by unfold addExp; fun_prop)] at this
    unfold pairCov cov
    simpa [addExp, lap] using this
  · intro h ν _
    unfold sharedCov cov
    have e1 : (fun z : Triple => addExp z.1 z.2.1 * addExp z.1 z.2.2) =
        fun z => (Real.exp (-(z.1:ℝ))) ^ 2 * (Real.exp (-(z.2.1:ℝ)) * Real.exp (-(z.2.2:ℝ))) := by
      funext z; simp only [addExp, sq, ← Real.exp_add]; ring_nf
    have e2 : (fun z : Triple => addExp z.1 z.2.1) =
        fun z => Real.exp (-(z.1:ℝ)) * Real.exp (-(z.2.1:ℝ)) := by
      funext z; simp only [addExp, ← Real.exp_add]; ring_nf
    have e3 : (fun z : Triple => addExp z.1 z.2.2) =
        fun z => Real.exp (-(z.1:ℝ)) * Real.exp (-(z.2.2:ℝ)) := by
      funext z; simp only [addExp, ← Real.exp_add]; ring_nf
    rw [e1, e2, e3]
    rw [integral_prod_mul (fun x : S => (Real.exp (-(x:ℝ))) ^ 2)
        (fun p : Pair => Real.exp (-(p.1:ℝ)) * Real.exp (-(p.2:ℝ))),
      integral_prod_mul (fun x : S => Real.exp (-(x:ℝ))) (fun p : Pair => Real.exp (-(p.1:ℝ))),
      integral_prod_mul (fun x : S => Real.exp (-(x:ℝ))) (fun p : Pair => Real.exp (-(p.2:ℝ)))]
    unfold pairCov cov lap at h
    simp only [NNReal.coe_one, neg_mul, one_mul] at h
    have hc := cheb (ν := ν) expneg_anti expneg_anti expneg_bdd expneg_bdd
    simp only [← sq] at hc
    have X1 : 0 ≤ ∫ x, Real.exp (-(x:ℝ)) ∂ν := integral_nonneg (fun x => (Real.exp_pos _).le)
    have A1 : 0 ≤ ∫ p, Real.exp (-(p.1:ℝ)) ∂μ := integral_nonneg (fun x => (Real.exp_pos _).le)
    have B1 : 0 ≤ ∫ p, Real.exp (-(p.2:ℝ)) ∂μ := integral_nonneg (fun x => (Real.exp_pos _).le)
    set x1 := ∫ x, Real.exp (-(x:ℝ)) ∂ν
    set x2 := ∫ x, Real.exp (-(x:ℝ)) ^ 2 ∂ν
    set P := ∫ p, Real.exp (-(p.1:ℝ)) * Real.exp (-(p.2:ℝ)) ∂μ
    set a1 := ∫ p, Real.exp (-(p.1:ℝ)) ∂μ
    set b1 := ∫ p, Real.exp (-(p.2:ℝ)) ∂μ
    have hP : a1 * b1 ≤ P := by linarith
    have hP0 : 0 ≤ P := le_trans (mul_nonneg A1 B1) hP
    have k1 : x1 ^ 2 * P ≤ x2 * P := mul_le_mul_of_nonneg_right hc hP0
    have k2 : x1 ^ 2 * (a1 * b1) ≤ x1 ^ 2 * P := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    nlinarith

end OMAProof400936c

open MeasureTheory OMAProof400936 OMAProof400936b OMAProof400936c in
theorem OMA.solution : type_of% @OMA.S_mo_400936.main :=
  ⟨fun μ _ => ⟨part1a μ, part1b μ⟩, part2, part3, part4⟩
