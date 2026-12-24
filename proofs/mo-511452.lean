import OMAStatements.S_mo_511452
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.LocallyFinite
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
For the two-dimensional periodic Cantor corridors, the intrinsic metric
has a continuous extension, whose asymptotic unit body is the closure of
speeds attainable by repeated integer translations.

For the strict disk bound, a sufficiently long near-straight route would
spend positive time in the product of two finite-stage cores. Shortfall
of the limiting Cantor set inside these cores is too small to accommodate
such a route, by a one-dimensional occupation estimate. This gives a
uniform loss in one direction. Conversely, one small straight shortcut
in the central gap and its integer translates strictly beat the diamond.
-/

section
open MeasureTheory Set Function Filter

namespace CantorRepair

theorem periodic_integral_ge_floor {g : ℝ → ℝ} (hp : Periodic g 1)
    (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hlo : ∀ x, 0 ≤ g x) (s t : ℝ) :
    (⌊t - s⌋ : ℝ) * (∫ x in (0 : ℝ)..1, g x) ≤ ∫ x in s..t, g x := by
  let n : ℤ := ⌊t - s⌋
  have hn : (n : ℝ) ≤ t - s := Int.floor_le _
  have hst : s + (n : ℝ) ≤ t := by linarith
  have hwhole := hp.intervalIntegral_add_zsmul_eq n s hi
  rw [hp.intervalIntegral_add_eq s 0] at hwhole
  simp only [zsmul_eq_mul, mul_one, zero_add] at hwhole
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s (s + (n : ℝ)))
    (hi (s + (n : ℝ)) t), hwhole]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst (fun x _ => hlo x))

theorem periodic_integral_ge_length_sub_one {g : ℝ → ℝ} (hp : Periodic g 1)
    (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hlo : ∀ x, 0 ≤ g x) (s t : ℝ) :
    (t - s - 1) * (∫ x in (0 : ℝ)..1, g x) ≤ ∫ x in s..t, g x := by
  have hmass : 0 ≤ ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => hlo x)
  have hf : t - s - 1 ≤ (⌊t - s⌋ : ℝ) := by
    have h := Int.lt_floor_add_one (t - s)
    linarith
  exact (mul_le_mul_of_nonneg_right hf hmass).trans (periodic_integral_ge_floor hp hi hlo s t)

theorem periodic_fast_line_integral_ge {g : ℝ → ℝ} (hp : Periodic g 1)
    (hi : ∀ a b, IntervalIntegrable g volume a b) (hlo : ∀ x, 0 ≤ g x)
    (a b d : ℝ) {c : ℝ} (hc : 0 < c) :
    (b - a - c⁻¹) * (∫ x in (0 : ℝ)..1, g x) ≤
      ∫ t in a..b, g (d + c * t) := by
  have hl := periodic_integral_ge_length_sub_one hp hi hlo (d + c * a) (d + c * b)
  rw [intervalIntegral.integral_comp_add_mul g hc.ne' d, smul_eq_mul]
  calc
    _ = c⁻¹ * ((d + c * b - (d + c * a) - 1) * (∫ x in (0 : ℝ)..1, g x)) := by
      field_simp [hc.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)

end CantorRepair

namespace CantorRepair
open scoped BigOperators

theorem finite_selected_intervals_le {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} {a b : ℝ} {s t : ι → ℝ} (hab : a ≤ b)
    (hst : ∀ i, s i ≤ t i) (ha : ∀ i, a ≤ s i) (hb : ∀ i, t i ≤ b)
    (hdisj : Pairwise (Disjoint on fun i => Ioc (s i) (t i)))
    (hfi : IntervalIntegrable f volume a b) (hpos : ∀ x, 0 ≤ f x) :
    (∑ i, ∫ x in s i..t i, f x) ≤ ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  have heq : (∑ i, ∫ x in s i..t i, f x) = ∑ i, ∫ x in Ioc (s i) (t i), f x := by
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_of_le (hst i)
  rw [heq]
  have hsub (i : ι) : Ioc (s i) (t i) ⊆ Ioc a b := Ioc_subset_Ioc (ha i) (hb i)
  rw [← integral_iUnion_fintype (fun _ => measurableSet_Ioc) hdisj
    (fun i => hfi.1.mono_set (hsub i))]
  exact setIntegral_mono_set hfi.1 (Eventually.of_forall hpos)
    (iUnion_subset hsub).eventuallyLE

end CantorRepair

namespace CantorRepair
open scoped BigOperators

theorem fast_line_selected_intervals_le {ι : Type*} [Fintype ι]
    {g slow : ℝ → ℝ} (hp : Periodic g 1)
    (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hlo : ∀ x, 0 ≤ g x) (hslow : ∀ x, 0 ≤ slow x)
    {a b d c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {s t : ι → ℝ} (hst : ∀ i, s i ≤ t i) (ha : ∀ i, a ≤ s i) (hb : ∀ i, t i ≤ b)
    (hdisj : Pairwise (Disjoint on fun i => Ioc (s i) (t i)))
    (hslow_one : ∀ i, ∀ x ∈ Icc (s i) (t i), slow x = 1)
    (hfi : IntervalIntegrable (fun x => slow x * g (d + c * x)) volume a b) :
    (∑ i, (t i - s i - c⁻¹) * (∫ x in (0 : ℝ)..1, g x)) ≤
      ∫ x in a..b, slow x * g (d + c * x) := by
  apply le_trans _ (finite_selected_intervals_le hab hst ha hb hdisj hfi
    (fun x => mul_nonneg (hslow x) (hlo _)))
  apply Finset.sum_le_sum
  intro i _
  have heq : (∫ x in s i..t i, slow x * g (d + c * x)) =
      ∫ x in s i..t i, g (d + c * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (s i) (t i) := by simpa only [uIcc_of_le (hst i)] using hx
    change slow x * g (d + c * x) = g (d + c * x)
    rw [hslow_one i x hx', one_mul]
  rw [heq]
  exact periodic_fast_line_integral_ge hp hi hlo (s i) (t i) d hc

end CantorRepair
end

section
open MeasureTheory Set

namespace CantorRepair

noncomputable def flag (S : Set ℝ) (x : ℝ) : ℝ := S.indicator (fun _ => (1 : ℝ)) x

theorem flag_intervalIntegrable {S : Set ℝ} (hS : MeasurableSet S) (a b : ℝ) :
    IntervalIntegrable (flag S) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1 : ℝ))
    (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)).indicator hS

theorem flag_cover_integrals {A X Y : Set ℝ} (hA : MeasurableSet A)
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {a b : ℝ} (hab : a ≤ b)
    (hcover : A ∩ Icc a b ⊆ X ∪ Y) :
    (∫ t in a..b, flag A t) ≤ (∫ t in a..b, flag X t) + (∫ t in a..b, flag Y t) := by
  rw [← intervalIntegral.integral_add (flag_intervalIntegrable hX a b)
    (flag_intervalIntegrable hY a b)]
  apply intervalIntegral.integral_mono_on hab (flag_intervalIntegrable hA a b)
    ((flag_intervalIntegrable hX a b).add (flag_intervalIntegrable hY a b))
  intro t ht
  by_cases h : t ∈ A
  · rcases hcover ⟨h, ht⟩ with hx | hy
    · by_cases hy : t ∈ Y <;> simp [flag, h, hx, hy]
    · by_cases hx : t ∈ X <;> simp [flag, h, hx, hy]
  · by_cases hx : t ∈ X <;> by_cases hy : t ∈ Y <;> simp [flag, h, hx, hy]

theorem reference_overlap_covered {f g l m : ℝ → ℝ} {B C U : Set ℝ}
    {a b ε : ℝ}
    (htube : ∀ ⦃x y⦄, x ∈ B → |y - x| ≤ ε → y ∈ U)
    (hf : ∀ t ∈ Icc a b, |f t - l t| ≤ ε)
    (hg : ∀ t ∈ Icc a b, |g t - m t| ≤ ε)
    (havoid : ∀ t ∈ Icc a b, ¬(f t ∈ C ∧ g t ∈ C)) :
    (l ⁻¹' B ∩ m ⁻¹' B) ∩ Icc a b ⊆ f ⁻¹' (U \ C) ∪ g ⁻¹' (U \ C) := by
  rintro t ⟨⟨hl, hm⟩, ht⟩
  have hfu := htube hl (hf t ht)
  have hgu := htube hm (hg t ht)
  by_cases hfc : f t ∈ C
  · exact Or.inr ⟨hgu, fun hgc => havoid t ht ⟨hfc, hgc⟩⟩
  · exact Or.inl ⟨hfu, hfc⟩

end CantorRepair
end

section
open Set

namespace CantorRepair

-- Definition copied verbatim from the merged statement.
def intervals (α : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(-1 / 2, 1 / 2)}
  | k + 1 => {p | ∃ q ∈ intervals α k,
      let m := (q.1 + q.2) / 2
      p = (q.1, m - α ^ (k + 1) / 2) ∨ p = (m + α ^ (k + 1) / 2, q.2)}

noncomputable def stageWidth (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (stageWidth α k - α^(k+1))/2

theorem interval_width_eq {α : ℝ} {k : ℕ} {p : ℝ × ℝ} (hp : p ∈ intervals α k) :
    p.2 - p.1 = stageWidth α k := by
  induction k generalizing p with
  | zero =>
    have he : p = (-1/2, 1/2) := hp
    subst p
    norm_num [stageWidth]
  | succ k ih =>
    obtain ⟨q, hq, hi⟩ := hp
    rcases hi with rfl | rfl <;> simp only [stageWidth] <;> linarith only [ih hq]

theorem stageWidth_tail_lt {α : ℝ} (ha : α < 1/3) (k : ℕ) :
    α^(k+1) < (1-2*α) * stageWidth α k := by
  induction k with
  | zero => norm_num [stageWidth]; linarith
  | succ k ih =>
    have hi := mul_lt_mul_of_pos_left ih (by norm_num : (0 : ℝ) < 1/2)
    simp only [stageWidth, pow_succ α (k+1)] at *
    nlinarith only [hi]

theorem stageWidth_pos {α : ℝ} (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    0 < stageWidth α k := by
  have hA : 0 < 1-2*α := by linarith
  have hp := (pow_pos hα (k+1)).trans (stageWidth_tail_lt ha k)
  exact pos_of_mul_pos_right hp hA.le

end CantorRepair

namespace CantorRepair

theorem stageWidth_mass_formula (α : ℝ) (k : ℕ) :
    (1-2*α) * ((2 : ℝ)^k * stageWidth α k) =
      1 - 3*α + α * (2*α)^k := by
  induction k with
  | zero => norm_num [stageWidth]; ring
  | succ k ih =>
    simp only [stageWidth]
    rw [pow_succ (2 : ℝ), pow_succ (2*α), pow_succ α]
    rw [mul_pow (2 : ℝ) α k] at ih ⊢
    -- Rewrite the previous stage contribution before balancing the removed gap.
    nlinarith only [ih]

def stageSet (α : ℝ) (k : ℕ) : Set ℝ :=
  {x | ∃ p ∈ intervals α k, x ∈ Icc p.1 p.2}

theorem stageSet_succ_subset {α : ℝ} (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    stageSet α (k+1) ⊆ stageSet α k := by
  rintro x ⟨p, hp, hx⟩
  obtain ⟨q, hq, hh⟩ := hp
  have hw : 0 ≤ q.2-q.1 := by rw [interval_width_eq hq]; exact (stageWidth_pos hα ha k).le
  have hpow : 0 ≤ α^(k+1) := (pow_pos hα _).le
  refine ⟨q, hq, ?_⟩
  rcases hh with rfl | rfl
  · exact ⟨hx.1, by linarith only [hx.2, hw, hpow]⟩
  · exact ⟨by linarith only [hx.1, hw, hpow], hx.2⟩

end CantorRepair

namespace CantorRepair

def StageCode : ℕ → Type
  | 0 => Unit
  | k+1 => StageCode k × Bool

instance stageCodeFintype (k : ℕ) : Fintype (StageCode k) := by
  induction k with
  | zero => change Fintype Unit; infer_instance
  | succ k ih => change Fintype (StageCode k × Bool); letI := ih; infer_instance

noncomputable def stageEndpoints (α : ℝ) : (k : ℕ) → StageCode k → ℝ × ℝ
  | 0, _ => (-1/2, 1/2)
  | k+1, (p,b) =>
    let q := stageEndpoints α k p
    let m := (q.1+q.2)/2
    if b then (m+α^(k+1)/2,q.2) else (q.1,m-α^(k+1)/2)

theorem stageEndpoints_mem (α : ℝ) (k : ℕ) (p : StageCode k) :
    stageEndpoints α k p ∈ intervals α k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨p,b⟩ := p
    cases b
    · exact ⟨stageEndpoints α k p, ih p, Or.inl rfl⟩
    · exact ⟨stageEndpoints α k p, ih p, Or.inr rfl⟩

theorem stageCode_surj {α : ℝ} {k : ℕ} {q : ℝ × ℝ} (hq : q ∈ intervals α k) :
    ∃ p : StageCode k, stageEndpoints α k p = q := by
  induction k generalizing q with
  | zero =>
    have he : q = (-1/2,1/2) := hq
    exact ⟨(), he.symm⟩
  | succ k ih =>
    obtain ⟨r,hr,h⟩ := hq
    obtain ⟨p,rfl⟩ := ih hr
    rcases h with rfl | rfl
    · exact ⟨(p,false), rfl⟩
    · exact ⟨(p,true), rfl⟩

theorem stageCode_card (k : ℕ) : Fintype.card (StageCode k) = 2^k := by
  induction k with
  | zero => simp [StageCode]
  | succ k ih =>
    change Fintype.card (StageCode k × Bool) = 2^(k+1)
    rw [Fintype.card_prod, ih, Fintype.card_bool, pow_succ]

end CantorRepair

namespace CantorRepair

def stageInterval (α : ℝ) (k : ℕ) (p : StageCode k) : Set ℝ :=
  Icc (stageEndpoints α k p).1 (stageEndpoints α k p).2

theorem stageInterval_child_subset {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (k : ℕ) (p : StageCode k) (b : Bool) :
    stageInterval α (k+1) (p,b) ⊆ stageInterval α k p := by
  have hp := stageEndpoints_mem α k p
  have hw : 0 ≤ (stageEndpoints α k p).2 - (stageEndpoints α k p).1 := by
    rw [interval_width_eq hp]; exact (stageWidth_pos hα ha k).le
  have ht : 0 ≤ α^(k+1) := (pow_pos hα _).le
  cases b
  · apply Icc_subset_Icc le_rfl
    change ((stageEndpoints α k p).1+(stageEndpoints α k p).2)/2-α^(k+1)/2 ≤
      (stageEndpoints α k p).2
    linarith only [hw,ht]
  · apply Icc_subset_Icc _ le_rfl
    change (stageEndpoints α k p).1 ≤
      ((stageEndpoints α k p).1+(stageEndpoints α k p).2)/2+α^(k+1)/2
    linarith only [hw,ht]

theorem stageIntervals_pairwise (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    Pairwise (fun i j => Disjoint (stageInterval α k i) (stageInterval α k j)) := by
  classical
  induction k with
  | zero =>
    intro i j hij
    let _ : Subsingleton (StageCode 0) := (inferInstance : Subsingleton Unit)
    exact (hij (Subsingleton.elim i j)).elim
  | succ k ih =>
    rintro ⟨p,b⟩ ⟨q,c⟩ hne
    by_cases he : p = q
    · subst q
      have hb : b ≠ c := fun h => hne (by rw [h])
      have hdis : Disjoint (stageInterval α (k+1) (p,false))
          (stageInterval α (k+1) (p,true)) := by
        rw [Set.disjoint_left]
        intro x hx hy
        have hx' : x ≤ ((stageEndpoints α k p).1+(stageEndpoints α k p).2)/2-α^(k+1)/2 := hx.2
        have hy' : ((stageEndpoints α k p).1+(stageEndpoints α k p).2)/2+α^(k+1)/2 ≤ x := hy.1
        linarith only [hx',hy',pow_pos hα (k+1)]
      cases b <;> cases c
      · exact (hb rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hb rfl).elim
    · exact (ih he).mono (stageInterval_child_subset hα ha k p b)
        (stageInterval_child_subset hα ha k q c)

theorem stageSet_eq_iUnion (α : ℝ) (k : ℕ) :
    stageSet α k = ⋃ p : StageCode k, stageInterval α k p := by
  ext x
  constructor
  · rintro ⟨r,hr,hx⟩
    obtain ⟨p,rfl⟩ := stageCode_surj hr
    exact mem_iUnion.mpr ⟨p,hx⟩
  · intro hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact ⟨stageEndpoints α k p,stageEndpoints_mem α k p,hp⟩

end CantorRepair

namespace CantorRepair
open MeasureTheory
open scoped BigOperators ENNReal

theorem stageSet_measurable (α : ℝ) (k : ℕ) : MeasurableSet (stageSet α k) := by
  rw [stageSet_eq_iUnion]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem stageSet_volume (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    volume (stageSet α k) = ENNReal.ofReal (2^k * stageWidth α k) := by
  rw [stageSet_eq_iUnion, measure_iUnion (stageIntervals_pairwise α hα ha k)
    (fun _ => measurableSet_Icc), tsum_fintype]
  have he (i : StageCode k) : volume (stageInterval α k i) = ENNReal.ofReal (stageWidth α k) := by
    rw [stageInterval, Real.volume_Icc, interval_width_eq (stageEndpoints_mem α k i)]
  simp only [he, Finset.sum_const, Finset.card_univ, stageCode_card, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
  simp

theorem stageSet_antitone (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    Antitone (stageSet α) :=
  antitone_nat_of_succ_le (stageSet_succ_subset hα ha)

end CantorRepair

namespace CantorRepair
open MeasureTheory Filter
open scoped Topology ENNReal

def baseCantor (α : ℝ) : Set ℝ := ⋂ k : ℕ, stageSet α k

theorem baseCantor_measurable (α : ℝ) : MeasurableSet (baseCantor α) :=
  MeasurableSet.iInter (stageSet_measurable α)

theorem stage_mass_tendsto (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    Tendsto (fun k : ℕ => (2:ℝ)^k * stageWidth α k) atTop
      (𝓝 ((1-3*α)/(1-2*α))) := by
  have hd : 0 < 1-2*α := by linarith
  have hp : Tendsto (fun k : ℕ => (2*α)^k) atTop (𝓝 (0:ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hh := ((hp.const_mul α).const_add (1-3*α)).div_const (1-2*α)
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun k =>
    (div_eq_iff hd.ne').mpr (by dsimp; linarith only [stageWidth_mass_formula α k])

theorem baseCantor_volume (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    volume (baseCantor α) = ENNReal.ofReal ((1-3*α)/(1-2*α)) := by
  have hf : ∃ i, volume (stageSet α i) ≠ ∞ :=
    ⟨0, by rw [stageSet_volume α hα ha]; exact ENNReal.ofReal_ne_top⟩
  have hlim := tendsto_measure_iInter_atTop (fun k => (stageSet_measurable α k).nullMeasurableSet)
    (stageSet_antitone α hα ha) hf
  have hlim₂ := (ENNReal.continuous_ofReal.tendsto _).comp (stage_mass_tendsto α hα ha)
  have hh : (volume ∘ stageSet α) =ᶠ[atTop]
      (ENNReal.ofReal ∘ (fun k : ℕ => (2:ℝ)^k * stageWidth α k)) :=
    Eventually.of_forall (stageSet_volume α hα ha)
  exact tendsto_nhds_unique hlim (hlim₂.congr' hh.symm)

end CantorRepair

namespace CantorRepair
open MeasureTheory Function

theorem stageSet_zero (α : ℝ) : stageSet α 0 = Icc (-1/2) (1/2) := by
  ext x
  constructor
  · rintro ⟨p,hp,hx⟩
    have hp' : p = (-1/2, 1/2) := hp
    simpa only [hp'] using hx
  · intro hx
    exact ⟨(-1/2,1/2),rfl,hx⟩

theorem stageSet_in_cell (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    stageSet α k ⊆ Icc (-1/2) (1/2) := by
  rw [← stageSet_zero α]
  exact stageSet_antitone α hα ha (Nat.zero_le k)

def unitPeriodize (S : Set ℝ) : Set ℝ := {x | ∃ j : ℤ, x - (j : ℝ) ∈ S}

theorem mem_unitPeriodize_add_int {S : Set ℝ} (x : ℝ) (n : ℤ) :
    x + (n : ℝ) ∈ unitPeriodize S ↔ x ∈ unitPeriodize S := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j-n, ?_⟩
    have he : x - ((j-n : ℤ) : ℝ) = x + (n : ℝ) - (j : ℝ) := by push_cast; ring
    rwa [he]
  · rintro ⟨j,hj⟩
    refine ⟨j+n, ?_⟩
    have he : x + (n : ℝ) - ((j+n : ℤ) : ℝ) = x - (j : ℝ) := by push_cast; ring
    rwa [he]

theorem unitPeriodize_measurable {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (unitPeriodize S) := by
  have he : unitPeriodize S = ⋃ j : ℤ, (fun x : ℝ => x - (j : ℝ)) ⁻¹' S := by
    ext x
    simp only [unitPeriodize, mem_ofPred_eq, mem_iUnion, mem_preimage]
  rw [he]
  exact MeasurableSet.iUnion fun j => (continuous_id.sub continuous_const).measurable hS

theorem unitPeriodize_mem_iff_on_open_cell {S : Set ℝ}
    (hS : S ⊆ Icc (-1/2) (1/2)) {x : ℝ} (hx : x ∈ Ioo (-(1/2)) (1/2)) :
    x ∈ unitPeriodize S ↔ x ∈ S := by
  constructor
  · rintro ⟨j,hj⟩
    have hj' := hS hj
    have hlo : (-1 : ℝ) < (j : ℝ) := by linarith only [hx.1, hj'.2]
    have hhi : (j : ℝ) < 1 := by linarith only [hx.2, hj'.1]
    have hlo' : (-1 : ℤ) < j := by exact_mod_cast hlo
    have hhi' : j < (1 : ℤ) := by exact_mod_cast hhi
    have hz : j = 0 := by omega
    simpa [hz] using hj
  · intro hx
    exact ⟨0,by simpa using hx⟩

end CantorRepair

namespace CantorRepair
open Filter MeasureTheory
open scoped Topology

theorem unitPeriodize_eq_iUnion (S : Set ℝ) :
    unitPeriodize S = ⋃ j : ℤ, (fun x : ℝ => x - (j : ℝ)) ⁻¹' S := by
  ext x
  simp only [unitPeriodize, mem_ofPred_eq, mem_iUnion, mem_preimage]

theorem stageSet_closed (α : ℝ) (k : ℕ) : IsClosed (stageSet α k) := by
  rw [stageSet_eq_iUnion]
  exact isClosed_iUnion_of_finite fun _ => isClosed_Icc

theorem baseCantor_closed (α : ℝ) : IsClosed (baseCantor α) :=
  isClosed_iInter (stageSet_closed α)

theorem unitPeriodize_open {S : Set ℝ} (hS : IsOpen S) : IsOpen (unitPeriodize S) := by
  rw [unitPeriodize_eq_iUnion]
  exact isOpen_iUnion fun j => hS.preimage (continuous_id.sub continuous_const)

theorem unitPeriodize_closed {S : Set ℝ} (hS : IsClosed S)
    (hb : S ⊆ Icc (-1/2) (1/2)) : IsClosed (unitPeriodize S) := by
  rw [unitPeriodize_eq_iUnion]
  have hl : LocallyFinite (fun j : ℤ => (fun x : ℝ => x - (j : ℝ)) ⁻¹' S) := by
    intro x
    refine ⟨Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    apply (finite_Icc (a := ⌊x-2⌋) (b := ⌈x+2⌉)).subset
    rintro j ⟨y, hyS, hy⟩
    have hy' : y - (j : ℝ) ∈ Icc (-1/2) (1/2) := hb hyS
    have hjmin : (⌊x-2⌋ : ℝ) ≤ (j : ℝ) := by
      linarith only [Int.floor_le (x-2), hy.1, hy'.2]
    have hjmax : (j : ℝ) ≤ (⌈x+2⌉ : ℝ) := by
      linarith only [Int.le_ceil (x+2), hy.2, hy'.1]
    exact ⟨by exact_mod_cast hjmin, by exact_mod_cast hjmax⟩
  exact hl.isClosed_iUnion fun _ => hS.preimage (continuous_id.sub continuous_const)

end CantorRepair

namespace CantorRepair
open MeasureTheory Filter Function
open scoped Topology ENNReal

def periodicStageGap (α : ℝ) (k : ℕ) : Set ℝ :=
  unitPeriodize (interior (stageSet α k)) \ unitPeriodize (baseCantor α)

theorem baseCantor_subset_stage (α : ℝ) (k : ℕ) : baseCantor α ⊆ stageSet α k :=
  iInter_subset _ k

theorem periodicStageGap_open (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    IsOpen (periodicStageGap α k) := by
  apply (unitPeriodize_open isOpen_interior).sdiff
  exact unitPeriodize_closed (baseCantor_closed α)
    ((baseCantor_subset_stage α 0).trans (stageSet_in_cell α hα ha 0))

theorem periodicStageGap_indicator_periodic (α : ℝ) (k : ℕ) :
    Periodic ((periodicStageGap α k).indicator (fun _ => (1 : ℝ))) 1 := by
  intro x
  have he (S : Set ℝ) : x+1 ∈ unitPeriodize S ↔ x ∈ unitPeriodize S := by
    simpa using (mem_unitPeriodize_add_int (S := S) x 1)
  have hmem : x+1 ∈ periodicStageGap α k ↔ x ∈ periodicStageGap α k := by
    simp only [periodicStageGap, Set.mem_sdiff, he]
  by_cases hx : x ∈ periodicStageGap α k
  · simp [hx, hmem.mpr hx]
  · simp [hx, show x+1 ∉ periodicStageGap α k from fun h => hx (hmem.mp h)]

theorem stageGap_volume_tendsto_zero (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    Tendsto (fun k => volume (stageSet α k \ baseCantor α)) atTop (𝓝 0) := by
  have hm (k : ℕ) : MeasurableSet (stageSet α k \ baseCantor α) :=
    (stageSet_measurable α k).diff (baseCantor_measurable α)
  have hanti : Antitone (fun k => stageSet α k \ baseCantor α) := by
    intro i j hij x hx
    exact ⟨stageSet_antitone α hα ha hij hx.1, hx.2⟩
  have hf : ∃ k, volume (stageSet α k \ baseCantor α) ≠ ∞ := by
    refine ⟨0, ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)⟩
    rw [stageSet_volume α hα ha]
    exact ENNReal.ofReal_ne_top
  have he : (⋂ k, stageSet α k \ baseCantor α) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hh := mem_iInter.mp hx
    exact (hh 0).2 (mem_iInter.mpr fun k => (hh k).1)
  simpa only [he, measure_empty, Function.comp_def] using
    tendsto_measure_iInter_atTop (fun k => (hm k).nullMeasurableSet) hanti hf

end CantorRepair

namespace CantorRepair
open MeasureTheory Filter
open scoped Topology ENNReal

theorem periodicStageGap_integral_le (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, (periodicStageGap α k).indicator (fun _ => (1 : ℝ)) x) ≤
      (volume (stageSet α k \ baseCantor α)).toReal := by
  let G := periodicStageGap α k
  have hG := (periodicStageGap_open α hα ha k).measurableSet
  have hs : G ∩ Ioo (-(1/2)) (1/2) ⊆ stageSet α k \ baseCantor α := by
    rintro x ⟨hx,hxc⟩
    have hb : baseCantor α ⊆ Icc (-1/2) (1/2) :=
      (baseCantor_subset_stage α k).trans (stageSet_in_cell α hα ha k)
    have hi : interior (stageSet α k) ⊆ Icc (-1/2) (1/2) :=
      interior_subset.trans (stageSet_in_cell α hα ha k)
    exact ⟨interior_subset ((unitPeriodize_mem_iff_on_open_cell hi hxc).mp hx.1),
      fun h => hx.2 ((unitPeriodize_mem_iff_on_open_cell hb hxc).mpr h)⟩
  have hf : volume (stageSet α k \ baseCantor α) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)
    rw [stageSet_volume α hα ha]
    exact ENNReal.ofReal_ne_top
  have he := (periodicStageGap_indicator_periodic α k).intervalIntegral_add_eq 0 (-1/2)
  norm_num at he
  rw [he, intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
    integral_Ioc_eq_integral_Ioo, setIntegral_indicator hG, setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_mono hf (measure_mono (fun _ hx => hs ⟨hx.2, hx.1⟩))

theorem periodicStageGap_integral_tendsto_zero (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    Tendsto (fun k => ∫ x in (0 : ℝ)..1, (periodicStageGap α k).indicator (fun _ => (1 : ℝ)) x)
      atTop (𝓝 0) := by
  have hh := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp
    (stageGap_volume_tendsto_zero α hα ha)
  simp only [ENNReal.toReal_zero, Function.comp_def] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro k
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    by_cases hx : x ∈ periodicStageGap α k <;> simp [hx]
  · exact periodicStageGap_integral_le α hα ha

end CantorRepair

namespace CantorRepair
open MeasureTheory
open scoped ENNReal BigOperators

noncomputable def trimmedInterval (α : ℝ) (k : ℕ) (p : StageCode k) : Set ℝ :=
  Icc ((stageEndpoints α k p).1 + stageWidth α k / 4)
    ((stageEndpoints α k p).2 - stageWidth α k / 4)

noncomputable def trimmedStage (α : ℝ) (k : ℕ) : Set ℝ :=
  ⋃ p : StageCode k, trimmedInterval α k p

theorem trimmedInterval_subset {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (k : ℕ) (p : StageCode k) : trimmedInterval α k p ⊆ stageInterval α k p := by
  apply Icc_subset_Icc
  · linarith only [stageWidth_pos hα ha k]
  · linarith only [stageWidth_pos hα ha k]

theorem trimmedStage_volume (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    volume (trimmedStage α k) = ENNReal.ofReal (2^k * (stageWidth α k / 2)) := by
  have hd : Pairwise (fun i j => Disjoint (trimmedInterval α k i) (trimmedInterval α k j)) :=
    fun i j hij => (stageIntervals_pairwise α hα ha k hij).mono
      (trimmedInterval_subset hα ha k i) (trimmedInterval_subset hα ha k j)
  rw [trimmedStage, measure_iUnion hd (fun _ => measurableSet_Icc), tsum_fintype]
  have hm (i : StageCode k) : volume (trimmedInterval α k i) =
      ENNReal.ofReal (stageWidth α k / 2) := by
    rw [trimmedInterval, Real.volume_Icc]
    congr 1
    linarith only [interval_width_eq (stageEndpoints_mem α k i)]
  simp only [hm, Finset.sum_const, Finset.card_univ, stageCode_card, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
  simp

theorem trimmedStage_buffer_periodic
    {α : ℝ} (hα : 0 < α) (ha : α < 1/3) (k : ℕ) {x y : ℝ}
    (hx : x ∈ unitPeriodize (trimmedStage α k))
    (hxy : |y-x| ≤ stageWidth α k/8) :
    y ∈ unitPeriodize (interior (stageSet α k)) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hj
  have hxp : (stageEndpoints α k p).1 + stageWidth α k/4 ≤ x-(j : ℝ) ∧
      x-(j : ℝ) ≤ (stageEndpoints α k p).2-stageWidth α k/4 := hp
  obtain ⟨hl,hr⟩ := abs_le.mp hxy
  have hw := stageWidth_pos hα ha k
  refine ⟨j, ?_⟩
  have hI : Ioo (stageEndpoints α k p).1 (stageEndpoints α k p).2 ⊆
      interior (stageSet α k) := by
    apply interior_maximal _ isOpen_Ioo
    intro z hz
    exact ⟨stageEndpoints α k p, stageEndpoints_mem α k p, Ioo_subset_Icc_self hz⟩
  exact hI ⟨by linarith only [hxp.1,hl,hw], by linarith only [hxp.2,hr,hw]⟩

end CantorRepair

namespace CantorRepair
open MeasureTheory Filter Function
open scoped ENNReal

theorem trimmedStage_in_open_cell (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    trimmedStage α k ⊆ Ioo (-(1/2)) (1/2) := by
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  have hw := stageWidth_pos hα ha k
  have hleft : (stageEndpoints α k p).1 + stageWidth α k/4 ≤ x := hp.1
  have hright : x ≤ (stageEndpoints α k p).2 - stageWidth α k/4 := hp.2
  have hInt : stageInterval α k p ⊆ Icc (-1/2) (1/2) := by
    intro y hy
    apply stageSet_in_cell α hα ha k
    exact ⟨stageEndpoints α k p, stageEndpoints_mem α k p, hy⟩
  have hlen : (stageEndpoints α k p).1 ≤ (stageEndpoints α k p).2 := by
    linarith only [interval_width_eq (stageEndpoints_mem α k p), hw]
  have hl := (hInt (left_mem_Icc.mpr hlen)).1
  have hr := (hInt (right_mem_Icc.mpr hlen)).2
  exact ⟨by linarith only [hleft, hl, hw], by linarith only [hright, hr, hw]⟩

theorem unitPeriodize_indicator_periodic (S : Set ℝ) :
    Periodic ((unitPeriodize S).indicator (fun _ => (1 : ℝ))) 1 := by
  intro x
  have he : x+1 ∈ unitPeriodize S ↔ x ∈ unitPeriodize S := by
    simpa using (mem_unitPeriodize_add_int (S := S) x 1)
  by_cases hx : x ∈ unitPeriodize S
  · simp [hx, he.mpr hx]
  · simp [hx, show x+1 ∉ unitPeriodize S from fun h => hx (he.mp h)]

theorem unitPeriodize_integral_of_subset_cell {S : Set ℝ} (hS : MeasurableSet S)
    (hb : S ⊆ Ioo (-(1/2)) (1/2)) :
    (∫ x in (0 : ℝ)..1, (unitPeriodize S).indicator (fun _ => (1 : ℝ)) x) =
      (volume S).toReal := by
  have he := (unitPeriodize_indicator_periodic S).intervalIntegral_add_eq 0 (-1/2)
  norm_num at he
  rw [he, intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
    integral_Ioc_eq_integral_Ioo, setIntegral_indicator (unitPeriodize_measurable hS),
    setIntegral_const, smul_eq_mul, mul_one]
  congr 2
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    exact (unitPeriodize_mem_iff_on_open_cell (hb.trans (by simpa only [neg_div] using (Ioo_subset_Icc_self : Ioo (-(1/2 : ℝ)) (1/2) ⊆ Icc (-(1/2)) (1/2)))) hx).mp hm
  · intro hx
    exact ⟨hb hx, ⟨0,by simpa using hx⟩⟩

theorem trimmedStage_period_mass (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, (unitPeriodize (trimmedStage α k)).indicator (fun _ => (1 : ℝ)) x) =
      (2:ℝ)^k * (stageWidth α k/2) := by
  rw [unitPeriodize_integral_of_subset_cell (by unfold trimmedStage; exact MeasurableSet.iUnion fun _ => measurableSet_Icc)
    (trimmedStage_in_open_cell α hα ha k), trimmedStage_volume α hα ha]
  exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by norm_num) _)
    (div_nonneg (stageWidth_pos hα ha k).le (by norm_num)))

end CantorRepair

namespace CantorRepair
open MeasureTheory
open scoped ENNReal

theorem unitPeriodize_two_cells {S : Set ℝ} (hS : S ⊆ Ioo (-(1/2)) (1/2))
    {y x : ℝ} (hx : x ∈ Icc y (y+1)) :
    x ∈ unitPeriodize S ↔
      x - (⌊y+1/2⌋ : ℝ) ∈ S ∨ x - ((⌊y+1/2⌋ : ℤ)+1 : ℝ) ∈ S := by
  let j : ℤ := ⌊y+1/2⌋
  change x ∈ unitPeriodize S ↔ x - (j : ℝ) ∈ S ∨ x - ((j : ℝ)+1) ∈ S
  constructor
  · rintro ⟨i,hi⟩
    have ho := hS hi
    have h1 : (j : ℝ) ≤ y+1/2 := Int.floor_le _
    have h2 : y+1/2 < (j : ℝ)+1 := Int.lt_floor_add_one _
    have hl : (j : ℝ)-1 < (i : ℝ) := by linarith only [h1,hx.1,ho.2]
    have hr : (i : ℝ) < (j : ℝ)+2 := by linarith only [h2,hx.2,ho.1]
    have hli : j-1 < i := by exact_mod_cast hl
    have hri : i < j+2 := by exact_mod_cast hr
    have h : i=j ∨ i=j+1 := by omega
    rcases h with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (by simpa only [Int.cast_add,Int.cast_one] using hi)
  · rintro (h|h)
    · exact ⟨j,h⟩
    · exact ⟨j+1,by simpa only [Int.cast_add,Int.cast_one] using h⟩

theorem trimmedStage_period_mass_lower (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ) :
    (1-3*α)/(2*(1-2*α)) ≤
      ∫ x in (0 : ℝ)..1, (unitPeriodize (trimmedStage α k)).indicator (fun _ => (1 : ℝ)) x := by
  have hm := measure_mono (baseCantor_subset_stage α k) (μ := volume)
  rw [baseCantor_volume α hα ha, stageSet_volume α hα ha] at hm
  have hh := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k) (stageWidth_pos hα ha k).le)).mp hm
  rw [trimmedStage_period_mass α hα ha, ← mul_div_assoc]
  rw [show 2*(1-2*α) = (1-2*α)*2 by ring, ← div_div]
  exact div_le_div_of_nonneg_right hh (by norm_num)

end CantorRepair

namespace CantorRepair

theorem interval_inside_window_of_margin {l r x a b w : ℝ}
    (hx : x ∈ Icc l r) (hm : x ∈ Icc (a+w) (b-w)) (hw : r-l ≤ w) :
    Icc l r ⊆ Icc a b := by
  exact Icc_subset_Icc (by linarith only [hx.2,hm.1,hw])
    (by linarith only [hx.1,hm.2,hw])

theorem periodic_trim_core_covered (α : ℝ) (hα : 0 < α) (ha : α < 1/3) (k : ℕ)
    {y x : ℝ} (hx : x ∈ unitPeriodize (trimmedStage α k))
    (hm : x ∈ Icc (y+stageWidth α k/2) (y+1-stageWidth α k/2)) :
    ∃ (j : ℤ) (p : StageCode k),
      (j = ⌊y+1/2⌋ ∨ j = ⌊y+1/2⌋+1) ∧
      x - (j : ℝ) ∈ trimmedInterval α k p ∧
      (∀ z ∈ trimmedInterval α k p, z + (j : ℝ) ∈ Icc y (y+1)) := by
  have hw := stageWidth_pos hα ha k
  have hh : x ∈ Icc y (y+1) := ⟨by linarith only [hm.1,hw], by linarith only [hm.2,hw]⟩
  have htwo := (unitPeriodize_two_cells (trimmedStage_in_open_cell α hα ha k) hh).mp hx
  have he : ∃ j : ℤ, (j = ⌊y+1/2⌋ ∨ j = ⌊y+1/2⌋+1) ∧
      x-(j : ℝ) ∈ trimmedStage α k := by
    rcases htwo with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,by simpa only [Int.cast_add,Int.cast_one] using h⟩
  obtain ⟨j,hj,hxj⟩ := he
  obtain ⟨p,hp⟩ := mem_iUnion.mp hxj
  refine ⟨j,p,hj,hp,?_⟩
  let q := stageEndpoints α k p
  have hp' : q.1+stageWidth α k/4 ≤ x-(j : ℝ) ∧
      x-(j : ℝ) ≤ q.2-stageWidth α k/4 := hp
  have hwidth : q.2 - q.1 = stageWidth α k :=
    interval_width_eq (stageEndpoints_mem α k p)
  intro z hz
  have hz' : q.1+stageWidth α k/4 ≤ z ∧ z ≤ q.2-stageWidth α k/4 := hz
  exact ⟨by linarith only [hm.1,hp'.2,hz'.1,hwidth],
    by linarith only [hm.2,hp'.1,hz'.2,hwidth]⟩

end CantorRepair

namespace CantorRepair
open Filter
open scoped Topology

theorem stageWidth_le_dyadic {α : ℝ} (ha : 0 ≤ α) (k : ℕ) :
    stageWidth α k ≤ (1/2 : ℝ)^k := by
  induction k with
  | zero => simp [stageWidth]
  | succ k ih =>
    rw [stageWidth, pow_succ (1/2 : ℝ)]
    linarith only [ih, pow_nonneg ha (k+1)]

theorem stageWidth_tendsto_zero {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    Tendsto (stageWidth α) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    (fun k => (stageWidth_pos hα ha k).le) (stageWidth_le_dyadic hα.le)

theorem choose_small_stage {α D W : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (hD : 0 < D) (hW : 0 < W) :
    ∃ k, stageWidth α k < W ∧
      (∫ x in (0 : ℝ)..1, (periodicStageGap α k).indicator (fun _ => (1 : ℝ)) x) < D := by
  have h1 := (stageWidth_tendsto_zero hα ha).eventually (gt_mem_nhds hW)
  have h2 := (periodicStageGap_integral_tendsto_zero α hα ha).eventually (gt_mem_nhds hD)
  exact (h1.and h2).exists

end CantorRepair
end

section
open Set MeasureTheory

namespace CantorRepair

noncomputable def windowShift (y : ℝ) (b : Bool) : ℤ :=
  if b then ⌊y+1/2⌋+1 else ⌊y+1/2⌋

noncomputable def windowLo (α : ℝ) (k : ℕ) (y : ℝ) (i : Bool × StageCode k) : ℝ :=
  (stageEndpoints α k i.2).1 + stageWidth α k/4 + (windowShift y i.1 : ℝ)

noncomputable def windowHi (α : ℝ) (k : ℕ) (y : ℝ) (i : Bool × StageCode k) : ℝ :=
  (stageEndpoints α k i.2).2 - stageWidth α k/4 + (windowShift y i.1 : ℝ)

def FullWindow (α : ℝ) (k : ℕ) (y : ℝ) :=
  {i : Bool × StageCode k // y ≤ windowLo α k y i ∧ windowHi α k y i ≤ y+1}

noncomputable instance fullWindow_fintype (α : ℝ) (k : ℕ) (y : ℝ) :
    Fintype (FullWindow α k y) := by
  classical
  unfold FullWindow
  infer_instance

theorem window_bounds_length (α : ℝ) (k : ℕ) (y : ℝ) (i : Bool × StageCode k) :
    windowHi α k y i - windowLo α k y i = stageWidth α k/2 := by
  unfold windowLo windowHi
  linarith only [interval_width_eq (stageEndpoints_mem α k i.2)]

theorem fullWindow_cover {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (k : ℕ) (y : ℝ) :
    unitPeriodize (trimmedStage α k) ∩ Icc (y+stageWidth α k/2) (y+1-stageWidth α k/2)
      ⊆ ⋃ i : FullWindow α k y, Icc (windowLo α k y i.1) (windowHi α k y i.1) := by
  rintro x ⟨hx,hm⟩
  obtain ⟨j,p,hj,hp,hall⟩ := periodic_trim_core_covered α hα ha k hx hm
  have he : ∃ b : Bool, windowShift y b = j := by
    rcases hj with rfl | rfl
    · exact ⟨false, by simp [windowShift]⟩
    · exact ⟨true, by simp [windowShift]⟩
  obtain ⟨b,hb⟩ := he
  let l := (stageEndpoints α k p).1 + stageWidth α k/4
  let r := (stageEndpoints α k p).2 - stageWidth α k/4
  have hlr : l ≤ r := by
    dsimp [l,r]
    linarith only [interval_width_eq (stageEndpoints_mem α k p),stageWidth_pos hα ha k]
  have hleft := (hall l (left_mem_Icc.mpr hlr)).1
  have hright := (hall r (right_mem_Icc.mpr hlr)).2
  have hi : y ≤ windowLo α k y (b,p) ∧ windowHi α k y (b,p) ≤ y+1 := by
    simpa only [windowLo,windowHi,hb,l,r] using And.intro hleft hright
  apply mem_iUnion.mpr
  refine ⟨⟨(b,p),hi⟩, ?_⟩
  change windowLo α k y (b,p) ≤ x ∧ x ≤ windowHi α k y (b,p)
  simp only [windowLo,windowHi,hb]
  exact ⟨by linarith only [hp.1], by linarith only [hp.2]⟩

end CantorRepair

namespace CantorRepair
open scoped ENNReal BigOperators

theorem shifted_trim_mem {α : ℝ} {k : ℕ} {y x : ℝ} {i : Bool × StageCode k} :
    x ∈ Icc (windowLo α k y i) (windowHi α k y i) ↔
      x - (windowShift y i.1 : ℝ) ∈ trimmedInterval α k i.2 := by
  simp only [windowLo, windowHi, trimmedInterval, mem_Icc]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem fullWindow_pairwise {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (k : ℕ) (y : ℝ) :
    Pairwise (fun i j : FullWindow α k y =>
      Disjoint (Icc (windowLo α k y i.1) (windowHi α k y i.1))
        (Icc (windowLo α k y j.1) (windowHi α k y j.1))) := by
  intro i j hne
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi := shifted_trim_mem.mp hxi
  have hj := shifted_trim_mem.mp hxj
  by_cases hb : i.1.1 = j.1.1
  · have hne' : i.1.2 ≠ j.1.2 := by
      intro he
      exact hne (Subtype.ext (Prod.ext hb he))
    have hdis := stageIntervals_pairwise α hα ha k hne'
    rw [← hb] at hj
    exact Set.disjoint_left.mp hdis (trimmedInterval_subset hα ha k _ hi)
      (trimmedInterval_subset hα ha k _ hj)
  · have hcell := trimmedStage_in_open_cell α hα ha k
    have hii := hcell (mem_iUnion.mpr ⟨i.1.2,hi⟩)
    have hjj := hcell (mem_iUnion.mpr ⟨j.1.2,hj⟩)
    have hh : ∀ b : Bool, b = false ∨ b = true := by intro b; cases b <;> simp
    rcases hh i.1.1 with hif | hit <;> rcases hh j.1.1 with hjf | hjt
    · exact hb (hif.trans hjf.symm)
    · rw [hif] at hii
      rw [hjt] at hjj
      simp only [windowShift, Bool.false_eq_true, ite_false, ite_true, Int.cast_add, Int.cast_one] at hii hjj
      exact (by linarith only [hii.2,hjj.1])
    · rw [hit] at hii
      rw [hjf] at hjj
      simp only [windowShift, Bool.false_eq_true, ite_false, ite_true, Int.cast_add, Int.cast_one] at hii hjj
      exact (by linarith only [hii.1,hjj.2])
    · exact hb (hit.trans hjt.symm)

theorem fullWindow_volume {α : ℝ} (hα : 0 < α) (ha : α < 1/3) (k : ℕ) (y : ℝ) :
    volume (⋃ i : FullWindow α k y, Icc (windowLo α k y i.1) (windowHi α k y i.1)) =
      ENNReal.ofReal ((Fintype.card (FullWindow α k y) : ℝ)*(stageWidth α k/2)) := by
  rw [measure_iUnion (fullWindow_pairwise hα ha k y) (fun _ => measurableSet_Icc), tsum_fintype]
  simp only [Real.volume_Icc, window_bounds_length, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end CantorRepair

namespace CantorRepair
open scoped ENNReal BigOperators

theorem fullWindow_length_lower {α : ℝ} (hα : 0 < α) (ha : α < 1/3) (k : ℕ) (y : ℝ) :
    (1-3*α)/(2*(1-2*α)) - stageWidth α k ≤
      (Fintype.card (FullWindow α k y) : ℝ)*(stageWidth α k/2) := by
  let B := unitPeriodize (trimmedStage α k)
  let T := ⋃ i : FullWindow α k y, Icc (windowLo α k y i.1) (windowHi α k y i.1)
  let w := stageWidth α k
  let l := y+w/2
  let r := y+1-w/2
  have hB : MeasurableSet B := unitPeriodize_measurable
    (by unfold trimmedStage; exact MeasurableSet.iUnion fun _ => measurableSet_Icc)
  have hf (a b : ℝ) := flag_intervalIntegrable hB a b
  have hw : 0 < w := stageWidth_pos hα ha k
  have hw1 : w ≤ 1 := (stageWidth_le_dyadic hα.le k).trans
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hl : y ≤ l := by dsimp [l]; linarith
  have hr : r ≤ y+1 := by dsimp [r]; linarith
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hcap (a b : ℝ) (hab : a ≤ b) : (∫ t in a..b, flag B t) ≤ b-a := by
    have hle := intervalIntegral.integral_mono_on hab (hf a b) intervalIntegrable_const
      (fun x _ => show flag B x ≤ (1 : ℝ) by by_cases hx : x ∈ B <;> simp [flag,hx])
    simpa using hle
  have hs := fullWindow_cover hα ha k y
  have ht : volume T ≠ ∞ := by rw [fullWindow_volume hα ha]; exact ENNReal.ofReal_ne_top
  have hcore : (∫ t in l..r, flag B t) ≤ (volume T).toReal := by
    unfold flag
    rw [intervalIntegral.integral_of_le hlr, setIntegral_indicator hB,
      setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_mono ht (measure_mono (fun x hx => hs ⟨hx.2,Ioc_subset_Icc_self hx.1⟩))
  have hperiod := (unitPeriodize_indicator_periodic (trimmedStage α k)).intervalIntegral_add_eq y 0
  simp only [zero_add] at hperiod
  have hmass := trimmedStage_period_mass_lower α hα ha k
  have hwhole : (1-3*α)/(2*(1-2*α)) ≤ ∫ t in y..y+1, flag B t := by
    unfold flag B
    rwa [hperiod]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf y l) (hf l (y+1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf l r) (hf r (y+1))] at hwhole
  rw [show volume T = ENNReal.ofReal ((Fintype.card (FullWindow α k y) : ℝ)*(w/2))
        from fullWindow_volume hα ha k y,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by linarith))] at hcore
  have hlcap := hcap y l hl
  have hrcap := hcap r (y+1) hr
  dsimp [l,r] at hwhole hlcap hrcap
  linarith only [hwhole,hcore,hlcap,hrcap]

end CantorRepair

namespace CantorRepair
open scoped BigOperators
open Function

theorem reference_overlap_quantified {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (k : ℕ) (x y : ℝ) {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hwidth : stageWidth α k ≤ (1-3*α)/(8*(1-2*α)))
    (hcount : (2 * (2 : ℝ)^k) / q ≤ (1-3*α)/(8*(1-2*α))) :
    R * ((1-3*α)/(1-2*α))^2 / 8 ≤
      ∫ t in (0 : ℝ)..R,
        flag (unitPeriodize (trimmedStage α k)) (y+R⁻¹*t) *
        flag (unitPeriodize (trimmedStage α k)) (x+(q/R)*t) := by
  let B := unitPeriodize (trimmedStage α k)
  let g := flag B
  let z := (1-3*α)/(1-2*α)
  have hz : 0 < z := by dsimp [z]; exact div_pos (by linarith) (by linarith)
  have hB : MeasurableSet B := unitPeriodize_measurable
    (by unfold trimmedStage; exact MeasurableSet.iUnion fun _ => measurableSet_Icc)
  have hg : Periodic g 1 := unitPeriodize_indicator_periodic _
  have hgi := flag_intervalIntegrable hB
  have hgpos (t : ℝ) : 0 ≤ g t := by by_cases ht : t ∈ B <;> simp [g,flag,ht]
  let I := FullWindow α k y
  let s (i : I) := R * (windowLo α k y i.1-y)
  let t (i : I) := R * (windowHi α k y i.1-y)
  have hst (i : I) : s i ≤ t i := by
    apply mul_le_mul_of_nonneg_left _ hR.le
    linarith only [window_bounds_length α k y i.1, stageWidth_pos hα ha k]
  have hs (i : I) : 0 ≤ s i := mul_nonneg hR.le (sub_nonneg.mpr i.2.1)
  have ht (i : I) : t i ≤ R := by
    have hm := mul_le_mul_of_nonneg_left (show windowHi α k y i.1-y ≤ 1 by linarith only [i.2.2]) hR.le
    simpa only [mul_one,t] using hm
  have hmap (i : I) (w : ℝ) : w ∈ Icc (s i) (t i) ↔
      y+R⁻¹*w ∈ Icc (windowLo α k y i.1) (windowHi α k y i.1) := by
    simp only [mem_Icc,s,t,inv_mul_eq_div]
    constructor
    · intro h
      have ha' := (le_div_iff₀ hR).mpr (by simpa only [mul_comm R] using h.1)
      have hb' := (div_le_iff₀ hR).mpr (by simpa only [mul_comm R] using h.2)
      exact ⟨by linarith only [ha'],by linarith only [hb']⟩
    · intro h
      have ha' := (le_div_iff₀ hR).mp (show windowLo α k y i.1-y ≤ w/R by linarith only [h.1])
      have hb' := (div_le_iff₀ hR).mp (show w/R ≤ windowHi α k y i.1-y by linarith only [h.2])
      exact ⟨by simpa only [mul_comm R] using ha',by simpa only [mul_comm R] using hb'⟩
  have hdis : Pairwise (Disjoint on fun i : I => Ioc (s i) (t i)) := by
    intro i j hij
    change Disjoint (Ioc (s i) (t i)) (Ioc (s j) (t j))
    rw [Set.disjoint_left]
    intro w hi hj
    exact Set.disjoint_left.mp (fullWindow_pairwise hα ha k y hij)
      ((hmap i w).mp (Ioc_subset_Icc_self hi)) ((hmap j w).mp (Ioc_subset_Icc_self hj))
  have hone (i : I) (w : ℝ) (hw : w ∈ Icc (s i) (t i)) : g (y+R⁻¹*w) = 1 := by
    have htrim := shifted_trim_mem.mp ((hmap i w).mp hw)
    have hB' : y+R⁻¹*w ∈ B := ⟨windowShift y i.1.1,mem_iUnion.mpr ⟨i.1.2,htrim⟩⟩
    simp [g,flag,hB']
  have hprod : IntervalIntegrable (fun w => g (y+R⁻¹*w) * g (x+(q/R)*w)) volume 0 R := by
    have hmeas : Measurable g := measurable_const.indicator hB
    have hG (a b : ℝ) : Measurable (fun w => g (a+b*w)) :=
      hmeas.comp (continuous_const.add (continuous_const.mul continuous_id)).measurable
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 1) (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      ((hG _ _).mul (hG _ _)).aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro w
    by_cases h1 : y+R⁻¹*w ∈ B <;> by_cases h2 : x+(q/R)*w ∈ B <;> simp [g,flag,h1,h2]
  have H := fast_line_selected_intervals_le hg hgi hgpos (fun w => hgpos (y+R⁻¹*w))
    hR.le (div_pos hq hR) hst hs ht hdis hone hprod
  have hterm (i : I) : t i - s i - (q/R)⁻¹ = R * (stageWidth α k/2 - 1/q) := by
    dsimp [s,t]
    rw [inv_div, show R * (windowHi α k y i.1 - y) - R * (windowLo α k y i.1 - y) =
      R * (windowHi α k y i.1 - windowLo α k y i.1) by ring, window_bounds_length]
    ring
  simp only [hterm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have hcard : (Fintype.card I : ℝ) ≤ 2 * (2 : ℝ)^k := by
    have hc : Fintype.card I ≤ Fintype.card (Bool × StageCode k) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_prod,Fintype.card_bool,stageCode_card] at hc
    exact_mod_cast hc
  have hlen := fullWindow_length_lower hα ha k y
  have hmass := trimmedStage_period_mass_lower α hα ha k
  have hdivide : (Fintype.card I : ℝ) / q ≤ (2 * (2 : ℝ)^k)/q :=
    div_le_div_of_nonneg_right hcard hq.le
  have e8 : (1-3*α)/(8*(1-2*α)) = z/8 := by
    rw [mul_comm (8 : ℝ), ← div_div]
  have e2 : (1-3*α)/(2*(1-2*α)) = z/2 := by
    rw [mul_comm (2 : ℝ), ← div_div]
  have hw := hwidth
  rw [e8] at hw
  have hc' := hcount
  rw [e8] at hc'
  rw [e2] at hlen hmass
  change z/2 ≤ ∫ t in (0 : ℝ)..1, g t at hmass
  have hcoeff : R*z/4 ≤ (Fintype.card I : ℝ)*(R*(stageWidth α k/2-1/q)) := by
    have hlin : z/4 ≤ (Fintype.card I : ℝ)*(stageWidth α k/2) - (Fintype.card I : ℝ)/q := by
      linarith only [hw, hc', hdivide, hlen]
    calc
      _ = R*(z/4) := by ring
      _ ≤ R*((Fintype.card I : ℝ)*(stageWidth α k/2) - (Fintype.card I : ℝ)/q) :=
        mul_le_mul_of_nonneg_left hlin hR.le
      _ = _ := by simp only [div_eq_mul_inv, one_mul]; ring
  have hmul := mul_le_mul hcoeff hmass (by positivity) (by linarith only [hcoeff, mul_pos hR hz])
  calc
    _ = (R*z/4)*(z/2) := by dsimp [z]; ring
    _ ≤ _ := by
      change _ ≤ ∫ t in (0 : ℝ)..R, g (y+R⁻¹*t)*g (x+(q/R)*t)
      exact hmul.trans (by simpa only [mul_assoc] using H)

end CantorRepair
end

section
open MeasureTheory Set

namespace CantorRepair

theorem scalar_displacement_error_le {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (v : ℝ) {a t b E : ℝ}
    (hat : a ≤ t) (htb : t ≤ b)
    (hE : (∫ x in a..b, |v - deriv f x|) ≤ E) :
    |f t - (f a + v * (t - a))| ≤ E := by
  have hac (c : ℝ) : AbsolutelyContinuousOnInterval f a c :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hint (c : ℝ) : IntervalIntegrable (fun x => v - deriv f x) volume a c :=
    intervalIntegrable_const.sub (hac c).intervalIntegrable_deriv
  have hFTC := (hac t).integral_deriv_eq_sub
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun x => v - deriv f x) hat
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hac t).intervalIntegrable_deriv,
    hFTC] at hnorm
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hnorm
  have heq : f t - (f a + v * (t - a)) = -((t - a) * v - (f t - f a)) := by ring
  rw [heq, abs_neg]
  refine hnorm.trans (le_trans ?_ hE)
  exact intervalIntegral.integral_mono_interval le_rfl hat htb
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hint b).abs

end CantorRepair

namespace CantorRepair

theorem integral_square_mean_le {e : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (he : IntervalIntegrable e volume a b)
    (he₂ : IntervalIntegrable (fun x => e x ^ 2) volume a b) :
    (∫ x in a..b, e x)^2 ≤ (b - a) * (∫ x in a..b, e x ^ 2) := by
  let A := ∫ x in a..b, e x
  let R := b - a
  have hR : 0 < R := sub_pos.mpr hab
  have hnonneg : 0 ≤ ∫ x in a..b, (e x - A / R)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have heq : (fun x => (e x - A / R)^2) =
      fun x => (e x^2 - (2 * (A / R)) * e x) + (A / R)^2 := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_add (he₂.sub (he.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub he₂ (he.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  change 0 ≤ ((∫ x in a..b, e x ^ 2) - (2 * (A / R)) * A) + R * (A / R)^2 at hnonneg
  have hscaled := mul_nonneg hR.le hnonneg
  have hrewrite : R * (((∫ x in a..b, e x ^ 2) - (2 * (A / R)) * A) + R * (A / R)^2)
      = R * (∫ x in a..b, e x ^ 2) - A^2 := by
    field_simp [hR.ne']; ring
  rw [hrewrite] at hscaled
  exact sub_nonneg.mp hscaled

end CantorRepair

namespace CantorRepair

theorem integral_abs_le_sqrt_of_energy {a b D : ℝ} (hab : a < b) {e : ℝ → ℝ}
    (he : IntervalIntegrable e volume a b)
    (he₂ : IntervalIntegrable (fun x => e x ^ 2) volume a b)
    (hD : (∫ x in a..b, e x ^ 2) ≤ 2 * D) :
    (∫ x in a..b, |e x|) ≤ Real.sqrt (2 * (b - a) * D) := by
  have hp : (fun x => |e x| ^ 2) = (fun x => e x ^ 2) := by
    funext x
    exact sq_abs _
  have hs := integral_square_mean_le (e := fun x => |e x|) hab he.abs (by rw [hp]; exact he₂)
  rw [hp] at hs
  apply Real.le_sqrt_of_sq_le
  refine hs.trans ?_
  calc
    _ ≤ (b - a) * (2 * D) := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hab.le)
    _ = _ := by ring

end CantorRepair

namespace CantorRepair

theorem squared_deriv_error_intervalIntegrable {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (v a b : ℝ) :
    IntervalIntegrable (fun x => (deriv f x - v)^2) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := ((K : ℝ) + |v|)^2)
    (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) ?_ ?_
  · exact (((measurable_deriv f).sub measurable_const).pow_const 2).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    have hd : |deriv f x| ≤ (K : ℝ) := by
      simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := x) hf)
    have hh : |deriv f x - v| ≤ (K : ℝ) + |v| :=
      (abs_sub _ _).trans (add_le_add_left hd _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (deriv f x - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2

end CantorRepair

namespace CantorRepair

theorem planar_velocity_energy {f g : ℝ → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    {u v a b : ℝ} (hab : a ≤ b) (hv : u^2 + v^2 = 1)
    (hs : ∀ᵐ t ∂volume, (deriv f t)^2 + (deriv g t)^2 ≤ 1) :
    (∫ t in a..b, (deriv f t - u)^2) + (∫ t in a..b, (deriv g t - v)^2) ≤
      2 * ((b-a) - (u * (f b - f a) + v * (g b - g a))) := by
  have hacf : AbsolutelyContinuousOnInterval f a b :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hacg : AbsolutelyContinuousOnInterval g a b :=
    hg.lipschitzOnWith.absolutelyContinuousOnInterval
  have hif := hacf.intervalIntegrable_deriv.const_mul u
  have hig := hacg.intervalIntegrable_deriv.const_mul v
  have hsf := squared_deriv_error_intervalIntegrable hf u a b
  have hsg := squared_deriv_error_intervalIntegrable hg v a b
  have hpt : ∀ᵐ t ∂volume, (deriv f t-u)^2 + (deriv g t-v)^2 ≤
      2 * (1 - (u * deriv f t + v * deriv g t)) := by
    filter_upwards [hs] with t ht
    nlinarith only [ht, hv]
  have hm := intervalIntegral.integral_mono_ae hab (hsf.add hsg)
    ((intervalIntegrable_const.sub (hif.add hig)).const_mul 2) hpt
  rw [intervalIntegral.integral_add hsf hsg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hif.add hig),
    intervalIntegral.integral_add hif hig,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hacf.integral_deriv_eq_sub, hacg.integral_deriv_eq_sub] at hm
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hm

end CantorRepair

namespace CantorRepair

theorem planar_trajectory_error {f g : ℝ → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    {u v a b : ℝ} (hab : a < b) (hv : u^2 + v^2 = 1)
    (hs : ∀ᵐ t ∂volume, (deriv f t)^2 + (deriv g t)^2 ≤ 1) :
    let E := Real.sqrt (2 * (b-a) * ((b-a) - (u * (f b - f a) + v * (g b - g a))))
    ((∫ t in a..b, |u - deriv f t|) ≤ E) ∧
      ((∫ t in a..b, |v - deriv g t|) ≤ E) ∧
      ∀ t ∈ Icc a b, |f t - (f a + u * (t-a))| ≤ E ∧
        |g t - (g a + v * (t-a))| ≤ E := by
  let D := (b-a) - (u * (f b - f a) + v * (g b - g a))
  let E := Real.sqrt (2 * (b-a) * D)
  change _ ≤ E ∧ _ ≤ E ∧ ∀ t ∈ Icc a b, _ ≤ E ∧ _ ≤ E
  have hsums := planar_velocity_energy hf hg hab.le hv hs
  have hfp : 0 ≤ ∫ t in a..b, (deriv f t-u)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hgp : 0 ≤ ∫ t in a..b, (deriv g t-v)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hcalc {h : ℝ → ℝ} {C : NNReal} (hh : LipschitzWith C h) (w : ℝ)
      (he : (∫ t in a..b, (deriv h t-w)^2) ≤ 2 * D) :
      (∫ t in a..b, |w - deriv h t|) ≤ E := by
    have hi : IntervalIntegrable (deriv h) volume a b :=
      hh.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
    have hh' := integral_abs_le_sqrt_of_energy hab (hi.sub intervalIntegrable_const)
      (squared_deriv_error_intervalIntegrable hh w a b) he
    simpa only [abs_sub_comm (deriv h _) w] using hh'
  have hfe : (∫ t in a..b, |u - deriv f t|) ≤ E :=
    hcalc hf u (by dsimp [D]; linarith only [hsums, hgp])
  have hge : (∫ t in a..b, |v - deriv g t|) ≤ E :=
    hcalc hg v (by dsimp [D]; linarith only [hsums, hfp])
  refine ⟨hfe, hge, fun t ht => ⟨?_, ?_⟩⟩
  · exact scalar_displacement_error_le hf u ht.1 ht.2 hfe
  · exact scalar_displacement_error_le hg v ht.1 ht.2 hge

end CantorRepair
end

section
open MeasureTheory Filter Set
open scoped Topology

namespace CantorRepair

theorem integral_smooth_primitive_along_lipschitz
    {f H φ : ℝ → ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hH : LipschitzWith L H) (hφ : ∀ x, HasDerivAt H (φ x) x) (a b : ℝ) :
    (∫ t in a..b, φ (f t) * deriv f t) = H (f b) - H (f a) := by
  have hac : AbsolutelyContinuousOnInterval (H ∘ f) a b :=
    (hH.comp hf).lipschitzOnWith.absolutelyContinuousOnInterval
  change (∫ t in a..b, φ (f t) * deriv f t) = (H ∘ f) b - (H ∘ f) a
  rw [← hac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf.ae_differentiableAt_real] with t ht _
  exact ((hφ (f t)).comp t ht.hasDerivAt).deriv.symm

theorem smooth_occupation_le {f H φ : ℝ → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hH : LipschitzWith L H)
    (hφ : ∀ x, HasDerivAt H (φ x) x) {a b v E : ℝ} (hab : a ≤ b)
    (hlo : ∀ x, 0 ≤ φ x) (hhi : ∀ x, φ x ≤ 1)
    (hocc : IntervalIntegrable (fun t => φ (f t)) volume a b)
    (hw : IntervalIntegrable (fun t => φ (f t) * deriv f t) volume a b)
    (herr : IntervalIntegrable (fun t => |v - deriv f t|) volume a b)
    (hE : (∫ t in a..b, |v - deriv f t|) ≤ E) :
    v * (∫ t in a..b, φ (f t)) ≤ H (f b) - H (f a) + E := by
  have hm := intervalIntegral.integral_mono_on hab ((hocc.const_mul v).sub hw) herr
    (fun t _ => show v * φ (f t) - φ (f t) * deriv f t ≤ |v - deriv f t| from
      calc
        v * φ (f t) - φ (f t) * deriv f t = (v - deriv f t) * φ (f t) := by ring
        _ ≤ |v - deriv f t| * φ (f t) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hlo _)
        _ ≤ |v - deriv f t| := mul_le_of_le_one_right (abs_nonneg _) (hhi _))
  rw [intervalIntegral.integral_sub (hocc.const_mul v) hw,
    intervalIntegral.integral_const_mul,
    integral_smooth_primitive_along_lipschitz hf hH hφ] at hm
  linarith only [hm, hE]

theorem smooth_occupation_le_of_continuous {f H φ : ℝ → ℝ} {K L : NNReal}
    (hf : LipschitzWith K f) (hH : LipschitzWith L H)
    (hφ : ∀ x, HasDerivAt H (φ x) x) (hc : Continuous φ)
    {a b v E : ℝ} (hab : a ≤ b)
    (hlo : ∀ x, 0 ≤ φ x) (hhi : ∀ x, φ x ≤ 1)
    (hE : (∫ t in a..b, |v - deriv f t|) ≤ E) :
    v * (∫ t in a..b, φ (f t)) ≤ H (f b) - H (f a) + E := by
  have hd : IntervalIntegrable (deriv f) volume a b :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
  have hc' : Continuous (fun t => φ (f t)) := hc.comp hf.continuous
  apply smooth_occupation_le hf hH hφ hab hlo hhi
    (hc'.intervalIntegrable a b) (hd.continuousOn_mul hc'.continuousOn) _ hE
  exact (intervalIntegrable_const.sub hd).abs

end CantorRepair
end

section
open MeasureTheory

namespace CantorRepair

theorem cutoff_primitive {φ : ℝ → ℝ} (hc : Continuous φ)
    (hlo : ∀ x, 0 ≤ φ x) (hhi : ∀ x, φ x ≤ 1) (c : ℝ) :
    LipschitzWith 1 (fun u => ∫ x in c..u, φ x) ∧
      ∀ x, HasDerivAt (fun u => ∫ t in c..u, φ t) (φ x) x := by
  have hd (x : ℝ) : HasDerivAt (fun u => ∫ t in c..u, φ t) (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt) ?_, hd⟩
  intro x
  rw [(hd x).deriv]
  exact_mod_cast (show ‖φ x‖ ≤ (1 : ℝ) by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hlo x)] using hhi x)

end CantorRepair
end

section
open MeasureTheory Filter Set
open scoped Topology

namespace CantorRepair

noncomputable def cutoff (G : Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 ((n : ℝ) * Metric.infDist x Gᶜ)

theorem cutoff_continuous (G : Set ℝ) (n : ℕ) : Continuous (cutoff G n) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))

theorem cutoff_nonneg (G : Set ℝ) (n : ℕ) (x : ℝ) : 0 ≤ cutoff G n x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)

theorem cutoff_le_one (G : Set ℝ) (n : ℕ) (x : ℝ) : cutoff G n x ≤ 1 :=
  min_le_left _ _

theorem cutoff_eventually_indicator {G : Set ℝ} (ho : IsOpen G)
    (hne : Gᶜ.Nonempty) (x : ℝ) :
    (fun n => cutoff G n x) =ᶠ[atTop] fun _ => G.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ G
  · have hp : 0 < Metric.infDist x Gᶜ :=
      (ho.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / Metric.infDist x Gᶜ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb := (div_le_iff₀ hp).mp
      (hN.trans (show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn))
    simp [cutoff, min_eq_left hb, hx]
  · exact Eventually.of_forall fun n => by
      have hz := Metric.infDist_zero_of_mem (show x ∈ Gᶜ from hx)
      simp [cutoff, hz, hx]

theorem cutoff_integral_tendsto {G : Set ℝ} (ho : IsOpen G)
    (hne : Gᶜ.Nonempty) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Tendsto (fun n => ∫ t in a..b, cutoff G n (f t)) atTop
      (𝓝 (∫ t in a..b, G.indicator (fun _ => (1 : ℝ)) (f t))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun n =>
      ((cutoff_continuous G n).comp hf).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg G n (f t))]
      exact cutoff_le_one _ _ _
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ =>
      tendsto_const_nhds.congr' (cutoff_eventually_indicator ho hne (f t)).symm

end CantorRepair
end

section
open MeasureTheory Filter Set
open scoped Topology

namespace CantorRepair

theorem gap_occupation_le {G : Set ℝ} (ho : IsOpen G)
    (hne : Gᶜ.Nonempty) {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    {a b v E : ℝ} (hab : a ≤ b)
    (hE : (∫ t in a..b, |v - deriv f t|) ≤ E) :
    v * (∫ t in a..b, G.indicator (fun _ => (1 : ℝ)) (f t)) ≤
      (∫ x in f a..f b, G.indicator (fun _ => (1 : ℝ)) x) + E := by
  have hs (n : ℕ) :
      v * (∫ t in a..b, cutoff G n (f t)) ≤ (∫ x in f a..f b, cutoff G n x) + E := by
    have hc := cutoff_continuous G n
    obtain ⟨hH, hφ⟩ := cutoff_primitive hc (cutoff_nonneg G n) (cutoff_le_one G n) (f a)
    have hi := smooth_occupation_le_of_continuous hf hH hφ hc hab
      (cutoff_nonneg G n) (cutoff_le_one G n) hE
    simpa using hi
  exact le_of_tendsto_of_tendsto
    ((cutoff_integral_tendsto ho hne hf.continuous a b).const_mul v)
    ((cutoff_integral_tendsto (f := id) ho hne continuous_id (f a) (f b)).add_const E)
    (Eventually.of_forall hs)

end CantorRepair
end

section
open MeasureTheory Set Function

namespace CantorRepair

theorem periodic_indicator_displacement_le {g : ℝ → ℝ} (hp : Periodic g 1)
    (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hlo : ∀ x, 0 ≤ g x) (hhi : ∀ x, g x ≤ 1) (s t : ℝ) (n : ℤ) :
    (∫ x in s..t, g x) ≤
      (n : ℝ) * (∫ x in (0 : ℝ)..1, g x) + |t - (s + (n : ℝ))| := by
  have hwhole := hp.intervalIntegral_add_zsmul_eq n s hi
  rw [hp.intervalIntegral_add_eq s 0] at hwhole
  simp only [zsmul_eq_mul, mul_one, zero_add] at hwhole
  have hrest := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := g) (a := s + (n : ℝ)) (b := t) (C := 1) (fun x _ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hlo x)] using hhi x)
  simp only [Real.norm_eq_abs, one_mul] at hrest
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s (s + (n : ℝ)))
    (hi (s + (n : ℝ)) t), hwhole]
  exact add_le_add_right ((le_abs_self _).trans hrest) _

theorem periodic_gap_occupation_le {G : Set ℝ} (ho : IsOpen G)
    (hne : Gᶜ.Nonempty) (hp : Periodic (G.indicator (fun _ => (1 : ℝ))) 1)
    {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    {a b v E : ℝ} (hab : a ≤ b)
    (hE : (∫ t in a..b, |v - deriv f t|) ≤ E)
    (n : ℤ) (hend : |f b - (f a + (n : ℝ))| ≤ E) :
    v * (∫ t in a..b, G.indicator (fun _ => (1 : ℝ)) (f t)) ≤
      (n : ℝ) * (∫ x in (0 : ℝ)..1, G.indicator (fun _ => (1 : ℝ)) x) + 2 * E := by
  have hi (s t : ℝ) : IntervalIntegrable (G.indicator (fun _ => (1 : ℝ))) volume s t := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)).indicator ho.measurableSet
  have hlo (x : ℝ) : 0 ≤ G.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ G <;> simp [hx]
  have hhi (x : ℝ) : G.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
    by_cases hx : x ∈ G <;> simp [hx]
  have h₁ := gap_occupation_le ho hne hf hab hE
  have h₂ := periodic_indicator_displacement_le hp hi hlo hhi (f a) (f b) n
  linarith only [h₁, h₂, hend]

end CantorRepair
end

section
open MeasureTheory Filter
namespace CantorRepair

theorem euclidean_coordinate_lipschitz {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {K : NNReal} (hγ : LipschitzWith K γ) (i : Fin 2) :
    LipschitzWith K (fun t => γ t i) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  exact (PiLp.dist_apply_le (γ s) (γ t) i).trans (hγ.dist_le_mul s t)

theorem euclidean_ae_squared_speed {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : LipschitzWith 1 γ) :
    ∀ᵐ t ∂volume, (deriv (fun r => γ r 0) t)^2 + (deriv (fun r => γ r 1) t)^2 ≤ 1 := by
  filter_upwards [hγ.ae_differentiableAt_real] with t ht
  have he (i : Fin 2) : deriv (fun r => γ r i) t = deriv γ t i := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hn : ‖deriv γ t‖ ≤ (1 : ℝ) := by
    exact_mod_cast norm_deriv_le_of_lipschitz (x₀ := t) hγ
  have hsq := pow_le_pow_left₀ (norm_nonneg (deriv γ t)) hn 2
  simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow, he] using hsq

end CantorRepair
end

section
open Set Filter
open scoped Topology
namespace CantorRepair

theorem edist_le_intervalVariation {X : Type*} [PseudoEMetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    edist (f a) (f b) ≤ eVariationOn f (Icc a b) := by
  rw [← eVariationOn.pair f a b]
  apply eVariationOn.mono f
  intro t ht
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩

theorem intervalVariation_add {X : Type*} [PseudoEMetricSpace X]
    (f : ℝ → X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) =
      eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)

theorem dist_le_cumulativeVariation_sub {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) {u a b : ℝ} (hua : u ≤ a) (hab : a ≤ b)
    (hfinite : eVariationOn f (Icc u b) ≠ ⊤) :
    dist (f a) (f b) ≤
      (eVariationOn f (Icc u b)).toReal - (eVariationOn f (Icc u a)).toReal := by
  have hleft : eVariationOn f (Icc u a) ≤ eVariationOn f (Icc u b) :=
    eVariationOn.mono f (fun _ h => ⟨h.1, h.2.trans hab⟩)
  have hright : eVariationOn f (Icc a b) ≤ eVariationOn f (Icc u b) :=
    eVariationOn.mono f (fun _ h => ⟨hua.trans h.1, h.2⟩)
  have ha : eVariationOn f (Icc u a) ≠ ⊤ := ne_top_of_le_ne_top hfinite hleft
  have hv : eVariationOn f (Icc a b) ≠ ⊤ := ne_top_of_le_ne_top hfinite hright
  have hd := ENNReal.toReal_mono hv (edist_le_intervalVariation f hab)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hd
  apply (le_sub_iff_add_le).2
  calc
    dist (f a) (f b) + (eVariationOn f (Icc u a)).toReal ≤
        (eVariationOn f (Icc a b)).toReal + (eVariationOn f (Icc u a)).toReal :=
      by simpa only [add_comm] using add_le_add_right hd (eVariationOn f (Icc u a)).toReal
    _ = (eVariationOn f (Icc u b)).toReal := by
      rw [add_comm, ← ENNReal.toReal_add ha hv, intervalVariation_add f hua hab]

theorem exists_lipschitz_factor_of_dist_le {X : Type*} [MetricSpace X]
    {S T : Set ℝ} {a : ℝ → ℝ} {f : ℝ → X}
    (hmap : MapsTo a S T) (hsurj : SurjOn a S T)
    (hle : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ dist (a x) (a y)) :
    ∃ g : ℝ → X, LipschitzOnWith 1 g T ∧ EqOn (g ∘ a) f S := by
  classical
  have lift : ∀ y ∈ T, ∃ x ∈ S, a x = y := fun y hy => hsurj hy
  let pick : ℝ → ℝ := fun y => if hy : y ∈ T then (lift y hy).choose else 0
  have hp (y : ℝ) (hy : y ∈ T) : pick y ∈ S ∧ a (pick y) = y := by
    simpa only [pick, dif_pos hy] using (lift y hy).choose_spec
  refine ⟨f ∘ pick, ?_, ?_⟩
  · intro x hx y hy
    rw [edist_dist, edist_dist]
    simp only [ENNReal.coe_one, one_mul]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Function.comp_apply, (hp x hx).2, (hp y hy).2] using
      hle (pick x) (hp x hx).1 (pick y) (hp y hy).1
  · intro x hx
    have ha := hp (a x) (hmap hx)
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [Function.comp_apply, ha.2, dist_self] using hle (pick (a x)) ha.1 x hx

theorem exists_arclength_factor_of_continuous_variation {X : Type*} [MetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hfinite : eVariationOn f (Icc a b) ≠ ⊤)
    (hcont : ContinuousOn (fun t => (eVariationOn f (Icc a t)).toReal) (Icc a b)) :
    ∃ g : ℝ → X,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn f (Icc a b)).toReal) ∧
      EqOn (fun t => g (eVariationOn f (Icc a t)).toReal) f (Icc a b) := by
  let v : ℝ → ℝ := fun t => (eVariationOn f (Icc a t)).toReal
  have hzero : v a = 0 := by
    simp only [v, Icc_self, eVariationOn.subsingleton f (subsingleton_singleton), ENNReal.toReal_zero]
  have hle (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ b) : v x ≤ v y := by
    have hmono : eVariationOn f (Icc a x) ≤ eVariationOn f (Icc a y) :=
      eVariationOn.mono f (fun _ h => ⟨h.1, h.2.trans hxy⟩)
    have hupper : eVariationOn f (Icc a y) ≤ eVariationOn f (Icc a b) :=
      eVariationOn.mono f (fun _ h => ⟨h.1, h.2.trans hy⟩)
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfinite hupper) hmono
  have hm : MapsTo v (Icc a b) (Icc 0 (v b)) := by
    intro x hx
    exact ⟨ENNReal.toReal_nonneg, hle x b hx.2 le_rfl⟩
  have hs : SurjOn v (Icc a b) (Icc 0 (v b)) := by
    rw [← hzero]
    exact intermediate_value_Icc hab hcont
  apply exists_lipschitz_factor_of_dist_le hm hs
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle x y hxy hy.2)), neg_sub]
    have hu : eVariationOn f (Icc a y) ≤ eVariationOn f (Icc a b) :=
      eVariationOn.mono f (fun _ h => ⟨h.1, h.2.trans hy.2⟩)
    exact dist_le_cumulativeVariation_sub f hx.1 hxy (ne_top_of_le_ne_top hfinite hu)
  · rw [dist_comm (f x) (f y), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle y x hyx hx.2))]
    have hu : eVariationOn f (Icc a x) ≤ eVariationOn f (Icc a b) :=
      eVariationOn.mono f (fun _ h => ⟨h.1, h.2.trans hx.2⟩)
    exact dist_le_cumulativeVariation_sub f hy.1 hyx (ne_top_of_le_ne_top hfinite hu)

theorem continuousOn_cumulativeVariation {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hfinite : eVariationOn f (Icc a b) ≠ ⊤) :
    ContinuousOn (fun t => (eVariationOn f (Icc a t)).toReal) (Icc a b) := by
  let S : Set ℝ := Icc a b
  let v : ℝ → ℝ := fun t => (eVariationOn f (Icc a t)).toReal
  change ContinuousOn v S
  have hBV : BoundedVariationOn f S :=
    hfinite
  have cut {r t : ℝ} (hr : a ≤ r) (ht : t ≤ b) :
      S ∩ Icc r t = Icc r t :=
    inter_eq_right.mpr (fun _ h => ⟨hr.trans h.1, h.2.trans ht⟩)
  have fin {r t : ℝ} (hr : a ≤ r) (ht : t ≤ b) :
      eVariationOn f (Icc r t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite
      (eVariationOn.mono f (fun _ h => ⟨hr.trans h.1, h.2.trans ht⟩))
  have hadd {y z : ℝ} (hy : a ≤ y) (hyz : y ≤ z) (hz : z ≤ b) :
      v y + (eVariationOn f (Icc y z)).toReal = v z := by
    simp only [v]
    rw [← ENNReal.toReal_add (fin le_rfl (hyz.trans hz)) (fin hy hz),
      intervalVariation_add f hy hyz]
  intro x hx
  have hsplit : S = (S ∩ Iic x) ∪ (S ∩ Ici x) := by
    ext y
    constructor
    · intro hy
      rcases le_total y x with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (h | h) <;> exact h.1
  rw [hsplit, continuousWithinAt_union]
  constructor
  · have h0 := hBV.tendsto_eVariationOn_Icc_zero_left
      ((hf x hx).mono inter_subset_left : ContinuousWithinAt f (S ∩ Iic x) x)
    have hsmall := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (h0.mono_left (nhdsWithin_mono x (inter_subset_left : S ∩ Iic x ⊆ S)))
    have hlim : Tendsto (fun y => v x - (eVariationOn f (S ∩ Icc y x)).toReal)
        (𝓝[S ∩ Iic x] x) (𝓝 (v x)) := by
      simpa only [Function.comp_apply, ENNReal.toReal_zero, sub_zero] using
        (tendsto_const_nhds (x := v x)).sub hsmall
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [cut hy.1.1 hx.2]
    exact (sub_eq_iff_eq_add.mpr (hadd hy.1.1 hy.2 hx.2).symm)
  · have h0 := hBV.tendsto_eVariationOn_Icc_zero_right x
      ((hf x hx).mono inter_subset_left : ContinuousWithinAt f (S ∩ Ici x) x)
    have hsmall := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (h0.mono_left (nhdsWithin_mono x (inter_subset_left : S ∩ Ici x ⊆ S)))
    have hlim : Tendsto (fun y => v x + (eVariationOn f (S ∩ Icc x y)).toReal)
        (𝓝[S ∩ Ici x] x) (𝓝 (v x)) := by
      simpa only [Function.comp_apply, ENNReal.toReal_zero, add_zero] using
        (tendsto_const_nhds (x := v x)).add hsmall
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [cut hx.1 hy.1.2]
    exact hadd hx.1 hy.2 hy.1.2

theorem exists_arclength_factor {X : Type*} [MetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfinite : eVariationOn f (Icc a b) ≠ ⊤) :
    ∃ g : ℝ → X,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn f (Icc a b)).toReal) ∧
      EqOn (fun t => g (eVariationOn f (Icc a t)).toReal) f (Icc a b) :=
  exists_arclength_factor_of_continuous_variation f hab hfinite
    (continuousOn_cumulativeVariation f hf hfinite)

theorem exists_arclength_same_route {X : Type*} [MetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfinite : eVariationOn f (Icc a b) ≠ ⊤) :
    ∃ g : ℝ → X,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn f (Icc a b)).toReal) ∧
      MapsTo g (Icc 0 (eVariationOn f (Icc a b)).toReal) (f '' Icc a b) ∧
      g 0 = f a ∧ g (eVariationOn f (Icc a b)).toReal = f b := by
  obtain ⟨g, hg, he⟩ := exists_arclength_factor f hab hf hfinite
  let v : ℝ → ℝ := fun x => (eVariationOn f (Icc a x)).toReal
  have hz : v a = 0 := by
    simp only [v, Icc_self, eVariationOn.subsingleton f (subsingleton_singleton), ENNReal.toReal_zero]
  have hsurj : SurjOn v (Icc a b) (Icc 0 (v b)) := by
    rw [← hz]
    exact intermediate_value_Icc hab (continuousOn_cumulativeVariation f hf hfinite)
  refine ⟨g, hg, ?_, ?_, he (right_mem_Icc.2 hab)⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hsurj hx
    exact ⟨y, hy, (he hy).symm.trans (congrArg g hxy)⟩
  · have ha := he (left_mem_Icc.2 hab)
    change g (v a) = f a at ha
    rwa [hz] at ha

theorem window_drift_bound (F : ℝ → ℝ) (T d : ℝ)
    (hstep : ∀ t, F (t + T) - F t ≤ T - d) (n : ℕ) :
    F ((n : ℝ) * T) - F 0 ≤ (n : ℝ) * (T - d) := by
  induction n with
  | zero => simp
  | succ n hn =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    calc
      F ((n : ℝ) * T + T) - F 0 =
          (F ((n : ℝ) * T + T) - F ((n : ℝ) * T)) + (F ((n : ℝ) * T) - F 0) :=
        (sub_add_sub_cancel _ _ _).symm
      _ ≤ (T - d) + (n : ℝ) * (T - d) := add_le_add (hstep _) hn
      _ = (n : ℝ) * (T - d) + (T - d) := add_comm _ _

theorem finite_window_drift_bound (F : ℝ → ℝ) (T d : ℝ) (n : ℕ)
    (hstep : ∀ k : ℕ, k < n → F ((k : ℝ) * T + T) - F ((k : ℝ) * T) ≤ T - d) :
    F ((n : ℝ) * T) - F 0 ≤ (n : ℝ) * (T - d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun k hk => hstep k (hk.trans (Nat.lt_succ_self n)))
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    calc
      F ((n : ℝ) * T + T) - F 0 =
          (F ((n : ℝ) * T + T) - F ((n : ℝ) * T)) + (F ((n : ℝ) * T) - F 0) :=
        (sub_add_sub_cancel _ _ _).symm
      _ ≤ (T - d) + (n : ℝ) * (T - d) :=
        add_le_add (hstep n (Nat.lt_succ_self n)) hn
      _ = (n : ℝ) * (T - d) + (T - d) := add_comm _ _

theorem finite_window_drift_with_remainder (F : ℝ → ℝ) {T d L : ℝ} (n : ℕ)
    (hT : 0 ≤ T) (hd : 0 ≤ d) (hceil : L ≤ ((n : ℝ) + 1) * T)
    (hstep : ∀ k : ℕ, k < n → F ((k : ℝ) * T + T) - F ((k : ℝ) * T) ≤ T - d)
    (hremainder : F L - F ((n : ℝ) * T) ≤ L - (n : ℝ) * T) :
    T * (F L - F 0) ≤ (T - d) * L + T * d := by
  have hwindow := finite_window_drift_bound F T d n hstep
  have hdef : F L - F 0 ≤ L - (n : ℝ) * d := by linarith only [hwindow, hremainder]
  have h1 := mul_le_mul_of_nonneg_left hdef hT
  have h2 := mul_le_mul_of_nonneg_left hceil hd
  linarith only [h1, h2]

theorem squared_velocity_error_le_deficit {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ ^ 2 + u₂ ^ 2 ≤ 1) (hv : v₁ ^ 2 + v₂ ^ 2 = 1) :
    (u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2 ≤
      2 * (1 - (u₁ * v₁ + u₂ * v₂)) := by
  linarith only [hu, hv]

theorem gap_budget_contradiction {v₁ v₂ x y b δR E : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hx : v₁ * x ≤ v₁ * δR + 2 * E)
    (hy : v₂ * y ≤ v₂ * δR + 2 * E)
    (hb : b ≤ x + y)
    (hm : 2 * δR * v₁ * v₂ + 2 * E * (v₁ + v₂) < b * v₁ * v₂) :
    False := by
  have Hx := mul_le_mul_of_nonneg_right hx hv₂.le
  have Hy := mul_le_mul_of_nonneg_right hy hv₁.le
  have Hb := mul_le_mul_of_nonneg_right hb (mul_nonneg hv₁.le hv₂.le)
  linarith only [Hx, Hy, Hb, hm]

end CantorRepair
end

section
open MeasureTheory Set Function

namespace CantorRepair

theorem planar_single_block_loss
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : LipschitzWith 1 γ)
    {B C U : Set ℝ} (hB : MeasurableSet B) (hG : IsOpen (U \ C))
    (hne : (U \ C)ᶜ.Nonempty) (hp : Periodic (flag (U \ C)) 1)
    {R u v ε Q δ : ℝ} (hR : 0 < R) (hu : 0 < u) (hv : 0 < v)
    (hunit : u^2 + v^2 = 1)
    (hδ : (∫ x in (0 : ℝ)..1, flag (U \ C) x) = δ)
    (n m : ℤ) (hn : u * R = n) (hm : v * R = m)
    (htube : ∀ ⦃x y⦄, x ∈ B → |y-x| ≤ ε → y ∈ U)
    (havoid : ∀ t ∈ Icc 0 R, ¬(γ t 0 ∈ C ∧ γ t 1 ∈ C))
    (hoverlap : Q ≤ ∫ t in (0 : ℝ)..R,
      flag (((fun x => γ 0 0 + u*x) ⁻¹' B) ∩ ((fun x => γ 0 1 + v*x) ⁻¹' B)) t)
    (hsmall : 2*(R*δ)*u*v + 2*ε*(u+v) < Q*u*v) :
    ε < Real.sqrt (2*R*(R - (u*(γ R 0-γ 0 0) + v*(γ R 1-γ 0 1)))) := by
  let f := fun t : ℝ => γ t 0
  let g := fun t : ℝ => γ t 1
  let l := fun x : ℝ => γ 0 0 + u*x
  let k := fun x : ℝ => γ 0 1 + v*x
  let G := U \ C
  let E := Real.sqrt (2*R*(R - (u*(γ R 0-γ 0 0) + v*(γ R 1-γ 0 1))))
  change ε < E
  by_contra! hE
  have hf := euclidean_coordinate_lipschitz hγ (0 : Fin 2)
  have hg := euclidean_coordinate_lipschitz hγ (1 : Fin 2)
  obtain ⟨hfE, hgE, htE⟩ := planar_trajectory_error hf hg hR hunit (euclidean_ae_squared_speed hγ)
  simp only [sub_zero] at hfE hgE htE
  have hfx (t : ℝ) (ht : t ∈ Icc 0 R) : |f t - l t| ≤ ε := (htE t ht).1.trans hE
  have hgx (t : ℝ) (ht : t ∈ Icc 0 R) : |g t - k t| ≤ ε := (htE t ht).2.trans hE
  have hcover := reference_overlap_covered htube hfx hgx havoid
  have hL : Measurable l := (continuous_const.add (continuous_const.mul continuous_id)).measurable
  have hK : Measurable k := (continuous_const.add (continuous_const.mul continuous_id)).measurable
  have hsum := flag_cover_integrals ((hL hB).inter (hK hB))
    (hf.continuous.measurable hG.measurableSet) (hg.continuous.measurable hG.measurableSet)
    hR.le hcover
  have hfn : |f R - (f 0 + (n : ℝ))| ≤ ε := by
    rw [← hn]; exact hfx R ⟨hR.le, le_rfl⟩
  have hgm : |g R - (g 0 + (m : ℝ))| ≤ ε := by
    rw [← hm]; exact hgx R ⟨hR.le, le_rfl⟩
  have hx := periodic_gap_occupation_le hG hne hp hf hR.le (hfE.trans hE) n hfn
  have hy := periodic_gap_occupation_le hG hne hp hg hR.le (hgE.trans hE) m hgm
  change u * (∫ t in (0 : ℝ)..R, flag G (f t)) ≤ (n : ℝ) *
    (∫ x in (0 : ℝ)..1, flag G x) + 2*ε at hx
  change v * (∫ t in (0 : ℝ)..R, flag G (g t)) ≤ (m : ℝ) *
    (∫ x in (0 : ℝ)..1, flag G x) + 2*ε at hy
  rw [show (∫ x in (0 : ℝ)..1, flag G x) = δ from hδ, ← hn, mul_assoc] at hx
  rw [show (∫ x in (0 : ℝ)..1, flag G x) = δ from hδ, ← hm, mul_assoc] at hy
  exact gap_budget_contradiction hu hv hx hy (hoverlap.trans hsum) hsmall

end CantorRepair
end

section
open MeasureTheory Set Function

namespace CantorRepair

theorem sqrt_deficit_to_drift {ε R F : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (h : ε < Real.sqrt (2 * R * (R - F))) :
    F ≤ R - ε^2 / (2 * R) := by
  have hpos : 0 < Real.sqrt (2 * R * (R - F)) := hε.trans_lt h
  have hE : 0 ≤ 2 * R * (R - F) := (Real.sqrt_pos.mp hpos).le
  have hs := pow_le_pow_left₀ hε h.le 2
  rw [Real.sq_sqrt hE] at hs
  have hq : ε^2 / (2 * R) ≤ R - F := (div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_comm (R-F)] using hs)
  linarith only [hq]

theorem translated_planar_block_drift
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : LipschitzWith 1 γ)
    {B C U : Set ℝ} (hB : MeasurableSet B) (hG : IsOpen (U \ C))
    (hne : (U \ C)ᶜ.Nonempty) (hp : Periodic (flag (U \ C)) 1)
    {R u v ε Q δ : ℝ} (hR : 0 < R) (hu : 0 < u) (hv : 0 < v)
    (hε : 0 ≤ ε) (hunit : u^2 + v^2 = 1)
    (hδ : (∫ x in (0 : ℝ)..1, flag (U \ C) x) = δ)
    (n m : ℤ) (hn : u * R = n) (hm : v * R = m)
    (htube : ∀ ⦃x y⦄, x ∈ B → |y-x| ≤ ε → y ∈ U)
    (havoid : ∀ t, ¬(γ t 0 ∈ C ∧ γ t 1 ∈ C))
    (hoverlap : ∀ x y, Q ≤ ∫ t in (0 : ℝ)..R,
      flag (((fun t => x + u*t) ⁻¹' B) ∩ ((fun t => y + v*t) ⁻¹' B)) t)
    (hsmall : 2*(R*δ)*u*v + 2*ε*(u+v) < Q*u*v) (s : ℝ) :
    u*(γ (s+R) 0-γ s 0) + v*(γ (s+R) 1-γ s 1) ≤ R - ε^2/(2*R) := by
  let g := fun t : ℝ => γ (s+t)
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := hγ.dist_le_mul (s+x) (s+y)
    simpa only [Real.dist_eq, add_sub_add_left_eq_sub, g] using hd
  have hh := planar_single_block_loss hg hB hG hne hp hR hu hv hunit hδ n m hn hm
    htube (fun t _ => havoid (s+t)) (hoverlap (g 0 0) (g 0 1)) hsmall
  apply sqrt_deficit_to_drift hR hε
  simpa only [g, add_zero] using hh

end CantorRepair

namespace CantorRepair

theorem planar_projected_lipschitz {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : LipschitzWith 1 γ) {u v : ℝ} (hv : u^2+v^2 = 1) :
    LipschitzWith 1 (fun t => u * γ t 0 + v * γ t 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd : ‖γ x - γ y‖ ≤ |x-y| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      using hγ.dist_le_mul x y
  have hds := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs] at hds
  let a := γ x 0 - γ y 0
  let b := γ x 1 - γ y 1
  change a^2+b^2 ≤ (x-y)^2 at hds
  have hb : (u*a+v*b)^2 ≤ a^2+b^2 := by
    have hh := congrArg (fun r : ℝ => r * (a^2+b^2)) hv
    nlinarith only [hh, sq_nonneg (v*a-u*b)]
  have hsq : |u*a+v*b|^2 ≤ |x-y|^2 := by
    rw [sq_abs, sq_abs]
    exact hb.trans hds
  have hle := (sq_le_sq₀ (abs_nonneg (u*a+v*b)) (abs_nonneg (x-y))).mp hsq
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  convert hle using 1
  congr 1
  dsimp [a, b]
  ring

theorem long_drift_from_windows {F : ℝ → ℝ} (hF : LipschitzWith 1 F)
    {R d L : ℝ} (hR : 0 < R) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hstep : ∀ t, F (t+R) - F t ≤ R-d) :
    R * (F L - F 0) ≤ (R-d)*L + R*d := by
  let n : ℕ := ⌊L/R⌋₊
  have hn : (n : ℝ) ≤ L/R := Nat.floor_le (div_nonneg hL hR.le)
  have hnc : L/R ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one (L/R)).le
  have hstart : (n : ℝ)*R ≤ L := (le_div_iff₀ hR).mp hn
  have hend : L ≤ ((n : ℝ)+1)*R := (div_le_iff₀ hR).mp hnc
  have hrem := hF.dist_le_mul L ((n : ℝ)*R)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hstart)] at hrem
  exact finite_window_drift_with_remainder F n hR.le hd hend
    (fun k _ => hstep ((k : ℝ)*R)) ((le_abs_self _).trans hrem)

end CantorRepair
end

section
open Set MeasureTheory Function
open scoped ENNReal

namespace CantorRepair

theorem periodicCantor_base_nonempty (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    (unitPeriodize (baseCantor α)).Nonempty := by
  have hvol : volume (baseCantor α) ≠ 0 := by
    rw [baseCantor_volume α hα ha, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (div_pos (by linarith) (by linarith))
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hvol
  exact ⟨x,0,by simpa using hx⟩

theorem flag_inter_preimage {B : Set ℝ} (f g : ℝ → ℝ) (t : ℝ) :
    flag (f ⁻¹' B ∩ g ⁻¹' B) t = flag B (g t)*flag B (f t) := by
  by_cases h1 : f t ∈ B <;> by_cases h2 : g t ∈ B <;> simp [flag,h1,h2]

theorem cantor_directional_block_bound (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    ∃ R u v d : ℝ, 0 < R ∧ 0 < u ∧ 0 < v ∧ 0 < d ∧ u^2+v^2=1 ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), LipschitzWith 1 γ →
        (∀ t, ¬(γ t 0 ∈ unitPeriodize (baseCantor α) ∧ γ t 1 ∈ unitPeriodize (baseCantor α))) →
        ∀ s, u*(γ (s+R) 0-γ s 0)+v*(γ (s+R) 1-γ s 1) ≤ R-d := by
  let c := (1-3*α)/(1-2*α)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  obtain ⟨k,hw,hgap⟩ := choose_small_stage hα ha (show 0 < c^2/32 by positivity)
    (show 0 < c/8 by positivity)
  have hx : 0 < (2 * (2:ℝ)^k)/(c/8) := by positivity
  obtain ⟨q,hq⟩ := exists_nat_gt ((2 * (2:ℝ)^k)/(c/8))
  have hqpos : 0 < (q:ℝ) := hx.trans hq
  let R := Real.sqrt ((q:ℝ)^2+1)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRs : R^2 = (q:ℝ)^2+1 := Real.sq_sqrt (by positivity)
  let u := (q:ℝ)/R
  let v := R⁻¹
  have hu : 0 < u := div_pos hqpos hR
  have hv : 0 < v := inv_pos.mpr hR
  have huv : u^2+v^2=1 := by
    dsimp [u,v]
    field_simp [hR.ne']
    linarith only [hRs]
  let δ := ∫ x in (0 : ℝ)..1, flag (periodicStageGap α k) x
  let Q := R*c^2/8
  let gap := Q*u*v - 2*(R*δ)*u*v
  have hgap_pos : 0 < gap := by
    have hg' : δ < c^2/32 := hgap
    have hh : 0 < Q - 2*(R*δ) := by
      dsimp [Q]
      nlinarith only [mul_lt_mul_of_pos_left hg' hR, mul_pos hR (sq_pos_of_pos hc)]
    have hp := mul_pos (mul_pos hh hu) hv
    dsimp [gap]
    nlinarith only [hp]
  let ε := min (stageWidth α k/8) (gap/(4*(u+v)))
  have hε : 0 < ε := lt_min (div_pos (stageWidth_pos hα ha k) (by norm_num : (0:ℝ) < 8))
    (div_pos hgap_pos (by positivity))
  have hsmall : 2*(R*δ)*u*v + 2*ε*(u+v) < Q*u*v := by
    have hb := (le_div_iff₀ (show 0 < 4*(u+v) by positivity)).mp (min_le_right (stageWidth α k/8) (gap/(4*(u+v))))
    dsimp [gap] at hgap_pos hb
    nlinarith only [hb,hgap_pos]
  let d := ε^2/(2*R)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨R,u,v,d,hR,hu,hv,hd,huv,?_⟩
  intro γ hγ hav s
  have hun : u*R = ((q:ℤ):ℝ) := by
    simp [u,hR.ne']
  have hvn : v*R = ((1:ℤ):ℝ) := by
    simp [v,hR.ne']
  have hcnt : (2*(2:ℝ)^k)/(q:ℝ) ≤ (1-3*α)/(8*(1-2*α)) := by
    have hh := (div_lt_iff₀ (show 0 < c/8 by positivity)).mp hq
    have hle : (2*(2:ℝ)^k)/(q:ℝ) ≤ c/8 := (div_le_iff₀ hqpos).mpr (by simpa only [mul_comm (c/8)] using hh.le)
    rw [show (1-3*α)/(8*(1-2*α)) = c/8 by rw [mul_comm (8:ℝ),←div_div]]
    exact hle
  have hw' : stageWidth α k ≤ (1-3*α)/(8*(1-2*α)) := by
    rw [mul_comm (8:ℝ),←div_div]
    exact hw.le
  have hO (x y : ℝ) : Q ≤ ∫ t in (0:ℝ)..R,
      flag ((fun t => x+u*t) ⁻¹' unitPeriodize (trimmedStage α k) ∩
        (fun t => y+v*t) ⁻¹' unitPeriodize (trimmedStage α k)) t := by
    simp only [flag_inter_preimage]
    exact reference_overlap_quantified hα ha k x y hR hqpos hw' hcnt
  have hne : (periodicStageGap α k)ᶜ.Nonempty := by
    obtain ⟨x,hx⟩ := periodicCantor_base_nonempty α hα ha
    exact ⟨x,fun hg => hg.2 hx⟩
  exact translated_planar_block_drift hγ
    (unitPeriodize_measurable (by unfold trimmedStage; exact MeasurableSet.iUnion fun _ => measurableSet_Icc))
    (periodicStageGap_open α hα ha k) hne (periodicStageGap_indicator_periodic α k)
    hR hu hv hε.le huv rfl (q:ℤ) 1 hun hvn
    (fun {_ _} hx hy => trimmedStage_buffer_periodic hα ha k hx (hy.trans (min_le_left _ _)))
    hav hO hsmall s

end CantorRepair

namespace CantorRepair

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def repairCorridors (α : ℝ) : Set Plane :=
  {x | ¬(x 0 ∈ unitPeriodize (baseCantor α) ∧ x 1 ∈ unitPeriodize (baseCantor α))}

theorem arclength_global_in_route {X : Type*} [MetricSpace X] (f : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfin : eVariationOn f (Icc a b) ≠ ⊤) {T : Set X} (hroute : MapsTo f (Icc a b) T) :
    ∃ γ : ℝ → X, LipschitzWith 1 γ ∧ (∀ t, γ t ∈ T) ∧
      γ 0 = f a ∧ γ (eVariationOn f (Icc a b)).toReal = f b := by
  let L := (eVariationOn f (Icc a b)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  obtain ⟨g,hg,hmap,h0,h1⟩ := exists_arclength_same_route f hab hf hfin
  let clamp := fun t : ℝ => min (max t 0) L
  have hclamp : LipschitzWith 1 clamp := (LipschitzWith.id.max_const 0).min_const L
  have hmem (t : ℝ) : clamp t ∈ Icc 0 L := ⟨le_min (le_max_right _ _) hL,min_le_right _ _⟩
  have hcl0 : clamp 0 = 0 := by simp [clamp,min_eq_left hL]
  have hcl1 : clamp L = L := by simp [clamp,max_eq_left hL]
  refine ⟨g ∘ clamp, ?_, ?_, ?_, ?_⟩
  · exact LipschitzWith.of_edist_le fun x y =>
      (hg (hmem x) (hmem y)).trans (by simpa using hclamp x y)
  · intro t
    obtain ⟨s,hs,he⟩ := hmap (hmem t)
    change g (clamp t) ∈ T
    rw [← he]
    exact hroute hs
  · simpa only [Function.comp_apply,hcl0] using h0
  · change g (clamp L) = f b
    rw [hcl1]
    exact h1

end CantorRepair
end

section
open Set MeasureTheory
open scoped ENNReal

namespace CantorRepair

theorem central_gap {α : ℝ} (hα : 0 < α) (ha : α < 1/3) {x : ℝ}
    (hx : |x| < α/2) : x ∉ unitPeriodize (baseCantor α) := by
  have hc : x ∈ Ioo (-(1/2)) (1/2) := by
    constructor
    · linarith only [neg_abs_le x,hx,ha]
    · linarith only [le_abs_self x,hx,ha]
  have hb : baseCantor α ⊆ Icc (-1/2) (1/2) :=
    (baseCantor_subset_stage α 0).trans (stageSet_in_cell α hα ha 0)
  intro h
  have hm := baseCantor_subset_stage α 1 ((unitPeriodize_mem_iff_on_open_cell hb hc).mp h)
  obtain ⟨p,hp,hxp⟩ := hm
  obtain ⟨q,hq,hpq⟩ := hp
  have he : q = (-1/2, 1/2) := hq
  subst q
  rcases hpq with rfl | rfl
  · have hu := hxp.2
    norm_num at hu
    linarith only [hu,neg_abs_le x,hx]
  · have hl := hxp.1
    norm_num at hl
    linarith only [hl,le_abs_self x,hx]

theorem repairCorridors_zero {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    (0 : Plane) ∈ repairCorridors α := by
  intro h
  exact central_gap hα ha (by rw [abs_zero]; linarith : |(0:ℝ)| < α/2) (by simpa using h.1)

theorem repairCorridors_open {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    IsOpen (repairCorridors α) := by
  have hc := unitPeriodize_closed (baseCantor_closed α)
    ((baseCantor_subset_stage α 0).trans (stageSet_in_cell α hα ha 0))
  have h (i : Fin 2) : IsClosed ((fun z : Plane => z i) ⁻¹' unitPeriodize (baseCantor α)) :=
    hc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((h 0).inter (h 1)).isOpen_compl

noncomputable def routeLengths (T : Set Plane) (a b : Plane) : Set ℝ :=
  {r | ∃ γ : ℝ → Plane,
    ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) T ∧
    γ 0 = a ∧ γ 1 = b ∧ eVariationOn γ (Icc 0 1) < ⊤ ∧
    r = (eVariationOn γ (Icc 0 1)).toReal}

theorem routeLengths_bddBelow (T : Set Plane) (a b : Plane) :
    BddBelow (routeLengths T a b) := by
  refine ⟨0, ?_⟩
  rintro r ⟨f,hc,hm,ha,hb,hf,rfl⟩
  exact ENNReal.toReal_nonneg

theorem repair_directional_bound_infs {α : ℝ} {R u v d : ℝ} (_hR : 0 < R)
    (hd : 0 ≤ R-d)
    (hbound : ∀ f : ℝ → Plane, ContinuousOn f (Icc 0 1) →
      MapsTo f (Icc 0 1) (repairCorridors α) → eVariationOn f (Icc 0 1) < ⊤ →
      R * (u*(f 1 0-f 0 0) + v*(f 1 1-f 0 1)) ≤
        (R-d)*(eVariationOn f (Icc 0 1)).toReal + R*d)
    (a b : Plane) (hne : (routeLengths (repairCorridors α) a b).Nonempty) :
    R * (u*(b 0-a 0)+v*(b 1-a 1)) ≤ (R-d)*sInf (routeLengths (repairCorridors α) a b)+R*d := by
  by_cases hzero : R-d=0
  · obtain ⟨r,f,hc,hm,ha,hb,hf,hr⟩ := hne
    simpa only [hzero,zero_mul,zero_add,ha,hb] using hbound f hc hm hf
  · have hp := lt_of_le_of_ne hd (Ne.symm hzero)
    have hh : (R * (u*(b 0-a 0)+v*(b 1-a 1)) - R*d)/(R-d) ≤
        sInf (routeLengths (repairCorridors α) a b) := by
      apply le_csInf hne
      rintro r ⟨f,hc,hm,ha,hb,hf,rfl⟩
      apply (div_le_iff₀ hp).mpr
      have H := hbound f hc hm hf
      rw [ha,hb] at H
      linarith only [H]
    have hh' := (div_le_iff₀ hp).mp hh
    linarith only [hh']

end CantorRepair

namespace CantorRepair
open Filter Metric
open scoped Topology

theorem stage_midpoint_gap {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    (k : ℕ) (p : StageCode k) :
    let z := ((stageEndpoints α k p).1+(stageEndpoints α k p).2)/2
    z ∈ stageInterval α k p ∧ z ∉ stageSet α (k+1) := by
  let e := stageEndpoints α k p
  let z := (e.1+e.2)/2
  have hw : 0 < e.2-e.1 := by
    rw [show e.2 - e.1 = stageWidth α k from interval_width_eq (stageEndpoints_mem α k p)]
    exact stageWidth_pos hα ha k
  have hz : z ∈ stageInterval α k p :=
    ⟨by dsimp [z]; linarith only [hw], by dsimp [z]; linarith only [hw]⟩
  refine ⟨hz,?_⟩
  intro he
  rw [stageSet_eq_iUnion] at he
  obtain ⟨⟨q,b⟩,hq⟩ := mem_iUnion.mp he
  have hq' := stageInterval_child_subset hα ha k q b hq
  have hpq : p=q := by
    by_contra hne
    exact Set.disjoint_left.mp (stageIntervals_pairwise α hα ha k hne) hz hq'
  subst q
  have hp : 0 < α^(k+1) := pow_pos hα _
  cases b
  · have hh : z ≤ (e.1+e.2)/2-α^(k+1)/2 := hq.2
    dsimp [z] at hh
    linarith only [hp,hh]
  · have hh : (e.1+e.2)/2+α^(k+1)/2 ≤ z := hq.1
    dsimp [z] at hh
    linarith only [hp,hh]

theorem cantor_gaps_dense {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    Dense ((unitPeriodize (baseCantor α))ᶜ) := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hbad : x ∈ unitPeriodize (baseCantor α)
  · obtain ⟨j,hj⟩ := hbad
    obtain ⟨k,hk,_⟩ := choose_small_stage hα ha (by norm_num : (0:ℝ)<1) hε
    have hn := baseCantor_subset_stage α k hj
    rw [stageSet_eq_iUnion] at hn
    obtain ⟨p,hxp⟩ := mem_iUnion.mp hn
    let e := stageEndpoints α k p
    let z := (e.1+e.2)/2
    change e.1 ≤ x-(j : ℝ) ∧ x-(j : ℝ) ≤ e.2 at hxp
    have hwidth : e.2-e.1 = stageWidth α k := interval_width_eq (stageEndpoints_mem α k p)
    have hw : 0 < e.2-e.1 := hwidth ▸ stageWidth_pos hα ha k
    have hz := stage_midpoint_gap hα ha k p
    change z ∈ stageInterval α k p ∧ z ∉ stageSet α (k+1) at hz
    have hbase : stageInterval α k p ⊆ Icc (-1/2) (1/2) := by
      intro w hw
      exact stageSet_in_cell α hα ha k ⟨e,stageEndpoints_mem α k p,hw⟩
    have hl := (hbase (left_mem_Icc.mpr (sub_nonneg.mp hw.le))).1
    have hr := (hbase (right_mem_Icc.mpr (sub_nonneg.mp hw.le))).2
    have hzc : z ∈ Ioo (-(1/2)) (1/2) :=
      ⟨by dsimp [z]; linarith only [hl,hw], by dsimp [z]; linarith only [hr,hw]⟩
    refine ⟨z+(j:ℝ), ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [z]
      exact ⟨by linarith only [hxp.2,hk,hwidth,hw], by linarith only [hxp.1,hk,hwidth,hw]⟩
    · intro hh
      have hcell := (baseCantor_subset_stage α 0).trans (stageSet_in_cell α hα ha 0)
      have hmem := (mem_unitPeriodize_add_int z j).mp hh
      exact hz.2 (baseCantor_subset_stage α (k+1)
        ((unitPeriodize_mem_iff_on_open_cell hcell hzc).mp hmem))
  · exact ⟨x,by simpa using hε,hbad⟩

end CantorRepair
end

section
open Set
open scoped ENNReal NNReal
namespace CantorRepair

noncomputable def pathVariation {a b : Plane} (p : Path a b) : ℝ≥0∞ :=
  eVariationOn p.extend (Icc 0 1)

theorem pathVariation_trans_le {a b c : Plane} (p : Path a b) (q : Path b c) :
    pathVariation (p.trans q) ≤ pathVariation p + pathVariation q := by
  unfold pathVariation
  have hsplit := eVariationOn.Icc_add_Icc (p.trans q).extend
    (s := (univ : Set ℝ)) (a := 0) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at hsplit
  rw [← hsplit]
  apply add_le_add
  · rw [eVariationOn.congr (g := p.extend ∘ fun t => 2*t)
      (fun t ht => Path.extend_trans_of_le_half p q ht.2)]
    apply eVariationOn.comp_le_of_monotoneOn
    · intro x hx y hy hxy
      change 2*x ≤ 2*y
      linarith
    · intro t ht
      change 0 ≤ 2*t ∧ 2*t ≤ 1
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  · rw [eVariationOn.congr (g := q.extend ∘ fun t => 2*t-1)
      (fun t ht => Path.extend_trans_of_half_le p q ht.1)]
    apply eVariationOn.comp_le_of_monotoneOn
    · intro x hx y hy hxy
      change 2*x-1 ≤ 2*y-1
      linarith
    · intro t ht
      change 0 ≤ 2*t-1 ∧ 2*t-1 ≤ 1
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

theorem affine_line_lipschitz (a b : Plane) :
    LipschitzWith ‖b-a‖₊ (fun t : ℝ => AffineMap.lineMap a b t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, Real.dist_eq]
  change ‖AffineMap.lineMap a b x - AffineMap.lineMap a b y‖ ≤ ‖b-a‖*|x-y|
  have h : AffineMap.lineMap a b x - AffineMap.lineMap a b y = (x-y) • (b-a) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_smul]
    abel
  rw [h,norm_smul,Real.norm_eq_abs,mul_comm]

theorem pathVariation_segment_le (a b : Plane) :
    pathVariation (Path.segment a b) ≤ ‖b-a‖ₑ := by
  unfold pathVariation
  rw [eVariationOn.congr (g := AffineMap.lineMap a b) (fun t ht => by
    rw [Path.extend_apply _ ht]
    rfl)]
  have h := (affine_line_lipschitz a b).lipschitzOnWith.comp_eVariationOn_le
    (g := id) (s := Icc (0:ℝ) 1) (t := univ) (mapsTo_univ _ _)
  change eVariationOn (fun t : ℝ => AffineMap.lineMap a b t) (Icc 0 1) ≤ (‖b-a‖₊ : ℝ≥0∞)
  simpa [Function.comp_def] using h

theorem axial_segment_in_corridors {α : ℝ} {a b : Plane} (i : Fin 2)
    (he : a i = b i) (hgap : a i ∉ unitPeriodize (baseCantor α)) :
    range (Path.segment a b) ⊆ repairCorridors α := by
  rintro p ⟨t,rfl⟩
  have hconst : (Path.segment a b t) i = a i := by
    simp only [Path.segment_apply,AffineMap.lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,← he]
    ring
  intro h
  fin_cases i
  · exact hgap (hconst ▸ h.1)
  · exact hgap (hconst ▸ h.2)

end CantorRepair

namespace CantorRepair
open scoped Matrix

noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl
theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl
theorem pt_eta (a : Plane) : pt (a 0) (a 1) = a := by
  ext i
  fin_cases i <;> rfl

theorem norm_pt_sub (x y s t : ℝ) :
    ‖pt x y - pt s t‖ ^ 2 = (x-s)^2 + (y-t)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,pt_apply_zero,pt_apply_one]

theorem norm_pt_sub_same_y (x s y : ℝ) : ‖pt x y - pt s y‖ = |x-s| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [norm_pt_sub,sq_abs,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem norm_pt_sub_same_x (x y t : ℝ) : ‖pt x y - pt x t‖ = |y-t| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [norm_pt_sub,sq_abs,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]

theorem routeLength_of_path {T : Set Plane} {a b : Plane} (p : Path a b)
    (hT : range p ⊆ T) (hp : pathVariation p ≠ ⊤) :
    (pathVariation p).toReal ∈ routeLengths T a b := by
  refine ⟨p.extend,p.extend.continuous.continuousOn,?_,p.extend_zero,p.extend_one,hp.lt_top,rfl⟩
  intro t ht
  rw [Path.extend_apply _ ht]
  exact hT (mem_range_self _)

theorem pathVariation_segment_real_le (a b : Plane) :
    (pathVariation (Path.segment a b)).toReal ≤ ‖b-a‖ :=
  (ENNReal.toReal_mono ENNReal.coe_ne_top (pathVariation_segment_le a b)).trans_eq rfl

theorem pathVariation_trans_real_le {a b c : Plane} {p : Path a b} {q : Path b c}
    (hp : pathVariation p ≠ ⊤) (hq : pathVariation q ≠ ⊤) :
    (pathVariation (p.trans q)).toReal ≤ (pathVariation p).toReal + (pathVariation q).toReal := by
  rw [← ENNReal.toReal_add hp hq]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp,hq⟩) (pathVariation_trans_le p q)

end CantorRepair

namespace CantorRepair
open Metric

def HasRouteLe (T : Set Plane) (a b : Plane) (L : ℝ) : Prop :=
  ∃ p : Path a b, range p ⊆ T ∧ pathVariation p ≠ ⊤ ∧
    (pathVariation p).toReal ≤ L

theorem HasRouteLe.chain {T : Set Plane} {a b c : Plane} {L M : ℝ}
    (hL : HasRouteLe T a b L) (hM : HasRouteLe T b c M) :
    HasRouteLe T a c (L+M) := by
  obtain ⟨p,hpT,hp,hpL⟩ := hL
  obtain ⟨q,hqT,hq,hqM⟩ := hM
  refine ⟨p.trans q, ?_, ?_, (pathVariation_trans_real_le hp hq).trans (add_le_add hpL hqM)⟩
  · rw [Path.trans_range]
    exact union_subset hpT hqT
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp,hq⟩) (pathVariation_trans_le p q)

theorem HasRouteLe.weaken {T : Set Plane} {a b : Plane} {L M : ℝ}
    (h : HasRouteLe T a b L) (hle : L ≤ M) : HasRouteLe T a b M := by
  obtain ⟨p,hpT,hp,hpL⟩ := h
  exact ⟨p,hpT,hp,hpL.trans hle⟩

theorem horizontal_route {α x z y : ℝ} (hy : y ∉ unitPeriodize (baseCantor α)) :
    HasRouteLe (repairCorridors α) (pt x y) (pt z y) |z-x| := by
  refine ⟨Path.segment _ _,axial_segment_in_corridors 1 rfl hy,?_,?_⟩
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (pathVariation_segment_le _ _)
  · exact (pathVariation_segment_real_le _ _).trans_eq (norm_pt_sub_same_y _ _ _)

theorem vertical_route {α x y z : ℝ} (hx : x ∉ unitPeriodize (baseCantor α)) :
    HasRouteLe (repairCorridors α) (pt x y) (pt x z) |z-y| := by
  refine ⟨Path.segment _ _,axial_segment_in_corridors 0 rfl hx,?_,?_⟩
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (pathVariation_segment_le _ _)
  · exact (pathVariation_segment_real_le _ _).trans_eq (norm_pt_sub_same_x _ _ _)

theorem corridor_l1_approx {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    {a b : Plane} (ha' : a ∈ repairCorridors α) (hb' : b ∈ repairCorridors α)
    {ε : ℝ} (hε : 0 < ε) :
    HasRouteLe (repairCorridors α) a b (|b 0-a 0| + |b 1-a 1| + ε) := by
  have hA : a 0 ∉ unitPeriodize (baseCantor α) ∨ a 1 ∉ unitPeriodize (baseCantor α) :=
    not_and_or.mp ha'
  have hB : b 0 ∉ unitPeriodize (baseCantor α) ∨ b 1 ∉ unitPeriodize (baseCantor α) :=
    not_and_or.mp hb'
  have he : 0 < ε/2 := by linarith
  nth_rw 1 [← pt_eta a, ← pt_eta b]
  rcases hA with hax | hay <;> rcases hB with hbx | hby
  · obtain ⟨r,hr,hgap⟩ := (Metric.dense_iff.mp (cantor_gaps_dense hα ha)) (a 1) (ε/2) he
    rw [Metric.mem_ball,Real.dist_eq] at hr
    have h := ((vertical_route (y := a 1) (z := r) hax).chain
      (horizontal_route (x := a 0) (z := b 0) hgap)).chain (vertical_route (y := r) (z := b 1) hbx)
    apply h.weaken
    have htri : |b 1-r| ≤ |b 1-a 1|+|r-a 1| := by
      simpa only [abs_sub_comm (a 1) r] using (abs_sub_le (b 1) (a 1) r)
    linarith only [hr,htri]
  · exact ((vertical_route (y := a 1) (z := b 1) hax).chain
      (horizontal_route (x := a 0) (z := b 0) hby)).weaken (by linarith)
  · exact ((horizontal_route (x := a 0) (z := b 0) hay).chain
      (vertical_route (y := a 1) (z := b 1) hbx)).weaken (by linarith)
  · obtain ⟨r,hr,hgap⟩ := (Metric.dense_iff.mp (cantor_gaps_dense hα ha)) (a 0) (ε/2) he
    rw [Metric.mem_ball,Real.dist_eq] at hr
    have h := ((horizontal_route (x := a 0) (z := r) hay).chain
      (vertical_route (y := a 1) (z := b 1) hgap)).chain (horizontal_route (x := r) (z := b 0) hby)
    apply h.weaken
    have htri : |b 0-r| ≤ |b 0-a 0|+|r-a 0| := by
      simpa only [abs_sub_comm (a 0) r] using (abs_sub_le (b 0) (a 0) r)
    linarith only [hr,htri]

end CantorRepair

namespace CantorRepair
open scoped ENNReal

noncomputable def routeDist (T : Set Plane) (a b : Plane) : ℝ :=
  sInf (routeLengths T a b)

theorem corridor_routeLengths_nonempty {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    {a b : Plane} (ha' : a ∈ repairCorridors α) (hb' : b ∈ repairCorridors α) :
    (routeLengths (repairCorridors α) a b).Nonempty := by
  obtain ⟨p,ht,hfin,_⟩ := corridor_l1_approx hα ha ha' hb' zero_lt_one
  exact ⟨_,routeLength_of_path p ht hfin⟩

theorem corridor_routeDist_le_l1 {α : ℝ} (hα : 0 < α) (ha : α < 1/3)
    {a b : Plane} (ha' : a ∈ repairCorridors α) (hb' : b ∈ repairCorridors α) :
    routeDist (repairCorridors α) a b ≤ |b 0-a 0|+|b 1-a 1| := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,ht,hfin,hlen⟩ := corridor_l1_approx hα ha ha' hb' hε
  exact (csInf_le (routeLengths_bddBelow _ _ _) (routeLength_of_path p ht hfin)).trans hlen

theorem dist_le_routeDist {T : Set Plane} {a b : Plane}
    (hne : (routeLengths T a b).Nonempty) :
    dist a b ≤ routeDist T a b := by
  apply le_csInf hne
  rintro r ⟨γ,hc,hm,ha,hb,hfin,rfl⟩
  have hh := eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one : (0:ℝ) ∈ Icc 0 1)
    (right_mem_Icc.mpr zero_le_one)
  rw [ha,hb] at hh
  simpa only [dist_edist] using ENNReal.toReal_mono hfin.ne hh

end CantorRepair
end

section
open Set
open scoped ENNReal
namespace CantorRepair

theorem path_of_routeLength {T : Set Plane} {a b : Plane} {L : ℝ}
    (h : L ∈ routeLengths T a b) :
    ∃ p : Path a b, range p ⊆ T ∧ pathVariation p ≠ ⊤ ∧ (pathVariation p).toReal = L := by
  obtain ⟨f,hc,hm,ha,hb,hfin,rfl⟩ := h
  let p := Path.ofLine hc ha hb
  have he : pathVariation p = eVariationOn f (Icc 0 1) := by
    apply eVariationOn.congr
    intro t ht
    rw [Path.extend_apply _ ht]
    rfl
  refine ⟨p, ?_, by simpa only [he] using hfin.ne, by rw [he]⟩
  rintro x ⟨t,rfl⟩
  exact hm t.2

theorem routeDist_triangle {T : Set Plane} {a b c : Plane}
    (hab : (routeLengths T a b).Nonempty) (hbc : (routeLengths T b c).Nonempty) :
    routeDist T a c ≤ routeDist T a b + routeDist T b c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨l,hl,hll⟩ := exists_lt_of_csInf_lt hab
    (show routeDist T a b < routeDist T a b + ε/2 by linarith)
  obtain ⟨m,hm,hmm⟩ := exists_lt_of_csInf_lt hbc
    (show routeDist T b c < routeDist T b c + ε/2 by linarith)
  obtain ⟨p,hpT,hp,hpl⟩ := path_of_routeLength hl
  obtain ⟨q,hqT,hq,hqm⟩ := path_of_routeLength hm
  obtain ⟨r,hrT,hr,hrL⟩ := (show HasRouteLe T a b l from ⟨p,hpT,hp,hpl.le⟩).chain
    (show HasRouteLe T b c m from ⟨q,hqT,hq,hqm.le⟩)
  exact (csInf_le (routeLengths_bddBelow T a c) (routeLength_of_path r hrT hr)).trans
    (hrL.trans (by linarith only [hll,hmm]))

theorem pathVariation_symm_le {a b : Plane} (p : Path a b) :
    pathVariation p.symm ≤ pathVariation p := by
  unfold pathVariation
  have he : EqOn p.symm.extend (p.extend ∘ fun t : ℝ => 1-t) (Icc 0 1) := by
    intro t _
    exact p.extend_symm_apply t
  rw [eVariationOn.congr he]
  exact eVariationOn.comp_le_of_antitoneOn _ _ (fun x _ y _ hxy => by
    change 1-y ≤ 1-x; linarith) (fun x hx => ⟨by linarith only [hx.2],by linarith only [hx.1]⟩)

theorem pathVariation_symm {a b : Plane} (p : Path a b) :
    pathVariation p.symm = pathVariation p :=
  le_antisymm (pathVariation_symm_le p) (by simpa only [Path.symm_symm] using pathVariation_symm_le p.symm)

theorem routeLengths_symm (T : Set Plane) (a b : Plane) :
    routeLengths T a b = routeLengths T b a := by
  have h {x y : Plane} : routeLengths T x y ⊆ routeLengths T y x := by
    intro L hL
    obtain ⟨p,hT,hfinite,he⟩ := path_of_routeLength hL
    have hmem := routeLength_of_path p.symm (T := T) (by
      rintro z ⟨s,rfl⟩
      exact hT ⟨unitInterval.symm s,rfl⟩) (by simpa only [pathVariation_symm] using hfinite)
    simpa only [pathVariation_symm,he] using hmem
  exact subset_antisymm h h

theorem routeDist_symm (T : Set Plane) (a b : Plane) : routeDist T a b = routeDist T b a := by
  rw [routeDist,routeDist,routeLengths_symm T a b]

end CantorRepair
end

section
open Set
namespace CantorRepair

theorem repairCorridors_dense {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    Dense (repairCorridors α) := by
  rw [Metric.dense_iff]
  intro x ε he
  obtain ⟨r,hr,hg⟩ := Metric.dense_iff.mp (cantor_gaps_dense hα ha) (x 0) ε he
  refine ⟨pt r (x 1), ?_, fun h => hg h.1⟩
  rw [Metric.mem_ball,Real.dist_eq] at hr
  rw [Metric.mem_ball,dist_eq_norm]
  have hx : ‖pt r (x 1) - x‖ = |r-x 0| := by
    simpa only [pt_eta] using norm_pt_sub_same_y r (x 0) (x 1)
  exact hx.trans_lt hr

theorem corridorProfile_lipschitz {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    LipschitzOnWith 2 (routeDist (repairCorridors α) 0) (repairCorridors α) := by
  have h (x y : Plane) (hx : x ∈ repairCorridors α) (hy : y ∈ repairCorridors α) :
      routeDist (repairCorridors α) 0 x - routeDist (repairCorridors α) 0 y ≤
        2 * dist x y := by
    have t := routeDist_triangle (corridor_routeLengths_nonempty hα ha
      (repairCorridors_zero hα ha) hy) (corridor_routeLengths_nonempty hα ha hy hx)
    have hcoord (i : Fin 2) : |x i - y i| ≤ dist x y := by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le x y i
    linarith only [t, corridor_routeDist_le_l1 hα ha hy hx,hcoord 0,hcoord 1]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,abs_le]
  norm_num
  have h' := h y x hy hx
  rw [dist_comm y x] at h'
  exact ⟨by linarith only [h'], by linarith only [h x y hx hy]⟩

theorem exists_corridorProfile {α : ℝ} (hα : 0 < α) (ha : α < 1/3) :
    ∃ u : Plane → ℝ, LipschitzWith 2 u ∧ EqOn u (routeDist (repairCorridors α) 0)
      (repairCorridors α) ∧ (∀ x, ‖x‖ ≤ u x) ∧ (∀ x, u x ≤ |x 0| + |x 1|) := by
  obtain ⟨u,hu,he⟩ := (corridorProfile_lipschitz hα ha).extend_real
  have hz := repairCorridors_zero hα ha
  have hclosed : IsClosed {x : Plane | ‖x‖ ≤ u x ∧ u x ≤ |x 0| + |x 1|} :=
    (isClosed_le continuous_norm hu.continuous).inter (isClosed_le hu.continuous
      ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs))
  have hsub : repairCorridors α ⊆ {x : Plane | ‖x‖ ≤ u x ∧ u x ≤ |x 0| + |x 1|} := by
    intro x hx
    change ‖x‖ ≤ u x ∧ u x ≤ |x 0| + |x 1|
    rw [← he hx]
    constructor
    · simpa using dist_le_routeDist (corridor_routeLengths_nonempty hα ha hz hx)
    · simpa using corridor_routeDist_le_l1 hα ha hz hx
  have H (x : Plane) := closure_minimal hsub hclosed (repairCorridors_dense hα ha x)
  exact ⟨u,hu,he.symm,fun x => (H x).1,fun x => (H x).2⟩

end CantorRepair
end

section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology
noncomputable section
namespace CantorRepair

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def lattice {n : ℕ} (z : Fin n → ℤ) : E n := WithLp.toLp 2 fun i => (z i : ℝ)
def speedPoints {n : ℕ} (u : E n → ℝ) : Set (E n) :=
  {x | ∃ (z : Fin n → ℤ) (a : ℝ), 0 ≤ a ∧ a * u (lattice z) ≤ 1 ∧ x = a • lattice z}
def effectiveBody {n : ℕ} (u : E n → ℝ) : Set (E n) := closure (speedPoints u)
def normalized {n : ℕ} (u : E n → ℝ) (t : ℝ) : Set (E n) := {x | u (t • x) ≤ t}

theorem lattice_add {n : ℕ} (z w : Fin n → ℤ) :
    lattice (z + w) = lattice z + lattice w := by
  ext i
  simp [lattice, PiLp.toLp_apply, PiLp.add_apply]

theorem lattice_near {n : ℕ} (x : E n) :
    ∃ z : Fin n → ℤ, dist x (lattice z) ≤ Real.sqrt n := by
  let z : Fin n → ℤ := fun i => ⌊x i⌋
  refine ⟨z, ?_⟩
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : dist (x i) ((lattice z) i) ≤ 1 := by
        change dist (x i) ((z i : ℤ) : ℝ) ≤ 1
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (x i)]
      nlinarith [dist_nonneg (x := x i) (y := (lattice z) i)]
    _ = (n : ℝ) := by simp

theorem body_subset_ball {n : ℕ} {u : E n → ℝ} (hlo : ∀ x, ‖x‖ ≤ u x) :
    effectiveBody u ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  rintro x ⟨z, a, ha, hu, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (hlo _) ha).trans hu

section Shape

variable {n : ℕ} {u : E n → ℝ} {L : ℝ≥0}

theorem isCompact_effectiveBody (h_lower : ∀ x, ‖x‖ ≤ u x) :
    IsCompact (effectiveBody u) :=
  (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
    (body_subset_ball h_lower)

theorem lattice_nat_smul (k : ℕ) (z : Fin n → ℤ) :
    lattice (k • z) = (k : ℝ) • lattice z := by
  induction k with
  | zero =>
    simp [lattice]
    rfl
  | succ k ih =>
    rw [succ_nsmul, lattice_add, ih, Nat.cast_succ, add_smul, one_smul]

theorem repeated_upper (h_zero : u 0 = 0)
    (h_subadd : ∀ z w, u (lattice (z + w)) ≤ u (lattice z) + u (lattice w))
    (k : ℕ) (z : Fin n → ℤ) :
    u ((k : ℝ) • lattice z) ≤ (k : ℝ) * u (lattice z) := by
  induction k with
  | zero => simp [h_zero]
  | succ k ih =>
    rw [← lattice_nat_smul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    refine (h_subadd (k • z) z).trans ?_
    rw [lattice_nat_smul]
    exact add_le_add ih le_rfl

theorem eventually_speedPoint (h_lip : LipschitzWith L u)
    (h_lower : ∀ x, ‖x‖ ≤ u x) (h_zero : u 0 = 0)
    (h_subadd : ∀ z w, u (lattice (z + w)) ≤ u (lattice z) + u (lattice w))
    {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {y : E n} (hy : y ∈ speedPoints u) :
    ∀ᶠ t : ℝ in atTop, u (t • (r • y)) ≤ t * (r + d) := by
  obtain ⟨z, a, ha, hau, rfl⟩ := hy
  filter_upwards [eventually_ge_atTop (max 0 (((L : ℝ) * ‖lattice z‖) / d))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htr : 0 ≤ t * r := mul_nonneg ht0 hr
  let m : ℕ := ⌊t * r * a⌋₊
  have hmle : (m : ℝ) ≤ t * r * a := Nat.floor_le (mul_nonneg htr ha)
  have hmlt : t * r * a < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdist : dist (t • (r • (a • lattice z))) ((m : ℝ) • lattice z) ≤ ‖lattice z‖ := by
    rw [dist_eq_norm, smul_smul, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hmle)]
    simpa using mul_le_mul_of_nonneg_right (show t * r * a - (m : ℝ) ≤ 1 by linarith)
      (norm_nonneg (lattice z))
  have hcost : (m : ℝ) * u (lattice z) ≤ t * r := by
    calc
      (m : ℝ) * u (lattice z) ≤ (t * r * a) * u (lattice z) :=
        mul_le_mul_of_nonneg_right hmle ((norm_nonneg _).trans (h_lower _))
      _ = t * r * (a * u (lattice z)) := by ring
      _ ≤ t * r := by simpa using mul_le_mul_of_nonneg_left hau htr
  have herr : (L : ℝ) * ‖lattice z‖ ≤ t * d :=
    (div_le_iff₀ hd).mp ((le_max_right _ _).trans ht)
  calc
    u (t • (r • (a • lattice z))) ≤ u ((m : ℝ) • lattice z) + (L : ℝ) * ‖lattice z‖ :=
      (h_lip.le_add_mul _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))
    _ ≤ t * r + t * d :=
      add_le_add ((repeated_upper h_zero h_subadd m z).trans hcost) herr
    _ = t * (r + d) := by ring

theorem eventually_smul_effectiveBody_subset_normalized (h_lip : LipschitzWith L u)
    (h_lower : ∀ x, ‖x‖ ≤ u x) (h_zero : u 0 = 0)
    (h_subadd : ∀ z w, u (lattice (z + w)) ≤ u (lattice z) + u (lattice w))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ t : ℝ in atTop, r • effectiveBody u ⊆ normalized u t := by
  classical
  let d := (1 - r) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let ε := d / ((L : ℝ) + 1)
  have hdenom : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hd hdenom
  let U (y : speedPoints u) := Metric.ball (y : E n) ε
  have hcover : effectiveBody u ⊆ ⋃ y, U y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  obtain ⟨F, hF⟩ := (isCompact_effectiveBody h_lower).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  have hcenters : ∀ᶠ t : ℝ in atTop, ∀ y ∈ F, u (t • (r • (y : E n))) ≤ t * (r + d) := by
    apply (F.eventually_all).2
    intro y _
    exact eventually_speedPoint h_lip h_lower h_zero h_subadd hr.le hd y.property
  filter_upwards [eventually_ge_atTop (0 : ℝ), hcenters] with t ht htcenters
  rw [smul_set_subset_iff]
  intro x hx
  obtain ⟨y, hxy⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hy, hxy⟩ := mem_iUnion.mp hxy
  have hxy' : dist x (y : E n) ≤ ε := (Metric.mem_ball.mp hxy).le
  have hdist : dist (t • (r • x)) (t • (r • (y : E n))) ≤ t * ε := by
    have htr : 0 ≤ t * r := mul_nonneg ht hr.le
    rw [smul_smul, smul_smul, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg htr]
    calc
      t * r * dist x (y : E n) ≤ t * r * ε := mul_le_mul_of_nonneg_left hxy' htr
      _ = (t * ε) * r := by ring
      _ ≤ t * ε := by simpa using mul_le_mul_of_nonneg_left hr1.le (mul_nonneg ht hε.le)
  have hLε : (L : ℝ) * ε ≤ d := by
    calc
      (L : ℝ) * ε ≤ ((L : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ = d := by dsimp [ε]; rw [mul_comm, div_mul_cancel₀ _ hdenom.ne']
  change u (t • (r • x)) ≤ t
  calc
    u (t • (r • x)) ≤ u (t • (r • (y : E n))) + (L : ℝ) * (t * ε) :=
      (h_lip.le_add_mul _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))
    _ ≤ t * (r + d) + t * d := by
      apply add_le_add (htcenters y hy)
      rw [← mul_assoc, mul_comm (L : ℝ) t, mul_assoc]
      exact mul_le_mul_of_nonneg_left hLε ht
    _ = t := by dsimp [d]; ring

end Shape

theorem normalized_outer {n : ℕ} {u : E n → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L u) (hlo : ∀ x, ‖x‖ ≤ u x) {t : ℝ} (ht : 0 < t) :
    normalized u t ⊆ cthickening ((Real.sqrt n + (L : ℝ) * Real.sqrt n) / t) (effectiveBody u) := by
  let R : ℝ := Real.sqrt n
  let B : ℝ := (L : ℝ) * R
  have hB : 0 ≤ B := by dsimp [B, R]; positivity
  intro x hx
  change u (t • x) ≤ t at hx
  obtain ⟨z, hz⟩ := lattice_near (t • x)
  have hcost : u (lattice z) ≤ t + B := by
    have hl := hlip.dist_le_mul (lattice z) (t • x)
    rw [dist_comm (lattice z) (t • x), Real.dist_eq] at hl
    have hm := mul_le_mul_of_nonneg_left hz L.coe_nonneg
    linarith [le_abs_self (u (lattice z) - u (t • x))]
  have htB : 0 < t + B := by positivity
  let y : E n := (t + B)⁻¹ • lattice z
  have hy : y ∈ effectiveBody u := by
    apply subset_closure
    refine ⟨z, (t + B)⁻¹, (inv_pos.mpr htB).le, ?_, rfl⟩
    rw [inv_mul_le_iff₀ htB, mul_one]
    exact hcost
  have hz' : (t + B) • y = lattice z := by
    rw [show y = (t + B)⁻¹ • lattice z from rfl, smul_smul,
      mul_inv_cancel₀ htB.ne', one_smul]
  have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (body_subset_ball hlo hy)
  apply mem_cthickening_of_dist_le x y _ _ hy
  change dist x y ≤ (R + B) / t
  rw [le_div_iff₀ ht, mul_comm, dist_eq_norm, ← Real.norm_of_nonneg ht.le, ← norm_smul]
  have hv : t • (x - y) = (t • x - lattice z) + B • y := by
    rw [← hz', add_smul, smul_sub]
    abel
  rw [hv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [← dist_eq_norm]
  · rw [norm_smul, Real.norm_of_nonneg hB]
    simpa using mul_le_mul_of_nonneg_left hy' hB

theorem volume_limit {n : ℕ} {u : E n → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L u) (hlo : ∀ x, ‖x‖ ≤ u x)
    (hinner : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ t : ℝ in atTop,
      r • effectiveBody u ⊆ normalized u t) :
    Tendsto (fun t : ℝ => volume (normalized u t)) atTop (𝓝 (volume (effectiveBody u))) := by
  let K := effectiveBody u
  have hK : IsCompact K := isCompact_effectiveBody hlo
  have hscale : Tendsto (fun r : ℝ => volume (r • K)) (𝓝 1) (𝓝 (volume K)) := by
    have h : Continuous (fun r : ℝ => ENNReal.ofReal |r ^ Module.finrank ℝ (E n)|) := by
      exact ENNReal.continuous_ofReal.comp ((continuous_id.pow _).abs)
    simpa only [Measure.addHaar_smul, one_pow, abs_one, ENNReal.ofReal_one, one_mul] using
      (ENNReal.Tendsto.mul_const (h.tendsto 1) (b := volume K)
        (Or.inr hK.measure_lt_top.ne))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hFilt : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), a < volume (r • K) :=
      (Filter.Tendsto.eventually_const_lt ha hscale).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    obtain ⟨r, har, hr, hr'⟩ := (hev.and (hpos.and hlt)).exists
    filter_upwards [hinner r hr hr'] with t ht
    exact har.trans_le (measure_mono ht)
  · intro a ha
    let C : ℝ := Real.sqrt n + (L : ℝ) * Real.sqrt n
    have hT : Tendsto (fun t : ℝ => volume (cthickening (C / t) K)) atTop (𝓝 (volume K)) :=
      (tendsto_measure_cthickening_of_isCompact hK).comp (tendsto_id.const_div_atTop C)
    filter_upwards [Filter.Tendsto.eventually_lt_const ha hT,
      eventually_gt_atTop (0 : ℝ)] with t ht ht'
    exact (measure_mono (normalized_outer hlip hlo ht')).trans_lt ht

theorem tendsto_ratio {n : ℕ} {u : E n → ℝ}
    (hlo : ∀ x, ‖x‖ ≤ u x)
    (hV : Tendsto (fun t : ℝ => volume (normalized u t)) atTop (𝓝 (volume (effectiveBody u)))) :
    Tendsto (fun t : ℝ => (volume {x : E n | u x ≤ t}).toReal /
      (volume (closedBall (0 : E n) t)).toReal) atTop
      (𝓝 ((volume (effectiveBody u)).toReal / (volume (closedBall (0 : E n) 1)).toReal)) := by
  let B := closedBall (0 : E n) 1
  have hfinite : volume (effectiveBody u) ≠ ∞ :=
    ((measure_mono (body_subset_ball hlo)).trans_lt (measure_closedBall_lt_top (μ := volume))).ne
  have hVreal := (ENNReal.tendsto_toReal hfinite).comp hV
  refine (hVreal.div_const (volume B).toReal).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hS : t • normalized u t = {x : E n | u x ≤ t} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨t⁻¹ • x, ?_, ?_⟩
      swap
      · change t • (t⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      simpa [normalized, smul_smul, mul_inv_cancel₀ ht.ne'] using hx
  change (volume (normalized u t)).toReal / (volume B).toReal = _
  rw [← hS, ← smul_unitClosedBall_of_nonneg (E := E n) ht.le]
  rw [Measure.addHaar_smul_of_nonneg _ ht.le, Measure.addHaar_smul_of_nonneg _ ht.le,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')).symm

end CantorRepair

end
end

section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace CantorRepair

theorem corridor_lattice_translate {α : ℝ} {x : Plane} (hx : x ∈ repairCorridors α)
    (z : Fin 2 → ℤ) : x + lattice z ∈ repairCorridors α := by
  intro h
  exact hx ⟨(mem_unitPeriodize_add_int (x 0) (z 0)).mp h.1,
    (mem_unitPeriodize_add_int (x 1) (z 1)).mp h.2⟩

theorem lattice_in_corridor {α : ℝ} (hα : 0 < α) (ha : α < 1/3) (z : Fin 2 → ℤ) :
    lattice z ∈ repairCorridors α := by
  simpa using corridor_lattice_translate (repairCorridors_zero hα ha) z

theorem routeLengths_add_lattice {α : ℝ} (x y : Plane) (z : Fin 2 → ℤ) :
    routeLengths (repairCorridors α) x y ⊆
      routeLengths (repairCorridors α) (x + lattice z) (y + lattice z) := by
  rintro _ ⟨f,hc,hm,hx,hy,hl,rfl⟩
  let g := fun t => f t + lattice z
  have he : eVariationOn g (Icc 0 1) = eVariationOn f (Icc 0 1) := by
    unfold eVariationOn
    simp only [g, edist_add_right]
  refine ⟨g,hc.add continuousOn_const,fun t ht => corridor_lattice_translate (hm ht) z,
    by simp [g,hx],by simp [g,hy],by rwa [he],by rw [he]⟩

theorem profile_lattice_subadditive {α : ℝ} (hα : 0 < α) (ha : α < 1/3) {u : Plane → ℝ}
    (he : EqOn u (routeDist (repairCorridors α) 0) (repairCorridors α))
    (z w : Fin 2 → ℤ) : u (lattice (z + w)) ≤ u (lattice z) + u (lattice w) := by
  have hn {x y : Plane} (hx : x ∈ repairCorridors α) (hy : y ∈ repairCorridors α) := corridor_routeLengths_nonempty hα ha hx hy
  have hm := lattice_in_corridor hα ha
  have hz := repairCorridors_zero hα ha
  rw [he (hm (z+w)),he (hm z),he (hm w)]
  refine (routeDist_triangle (hn hz (hm z)) (hn (hm z) (hm (z+w)))).trans
    (add_le_add le_rfl ?_)
  apply le_csInf (hn hz (hm w))
  intro r hr
  apply csInf_le (routeLengths_bddBelow _ _ _)
  simpa only [zero_add,lattice_add,add_comm (lattice w)] using
    routeLengths_add_lattice 0 (lattice w) z hr

end CantorRepair
end

section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace CantorRepair

def diamond : Set Plane := {x | |x 0| + |x 1| ≤ 1}

theorem diamond_closed : IsClosed diamond :=
  isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs.add
    (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs) continuous_const

theorem diamond_area : (volume diamond).toReal = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-1]
  let B := Icc (fun _ : Fin 2 => (-1:ℝ)) (fun _ => (1:ℝ))
  have hd : LinearMap.det (Matrix.toLin' A) = -2 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    norm_num [A]
  have he : (WithLp.toLp 2) ⁻¹' diamond = (Matrix.toLin' A) ⁻¹' B := by
    ext x
    simp only [Set.mem_preimage,diamond,Set.mem_ofPred_eq,B,mem_Icc,
      Pi.le_def,Fin.forall_fin_two,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two]
    norm_num [A]
    rw [abs_eq_max_neg,abs_eq_max_neg]
    simp only [max_def]
    split <;> split <;> grind
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    diamond_closed.measurableSet.nullMeasurableSet,he,
    Measure.addHaar_preimage_linearMap volume (by rw [hd]; norm_num),hd,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  simp only [B,Real.volume_Icc_pi,Fin.prod_univ_two,ENNReal.toReal_mul]
  norm_num

theorem area_lt_of_extra_open {A B U : Set Plane} (hab : A ⊆ B) (hf : volume B ≠ ⊤)
    (ho : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ B) (hd : Disjoint A U) :
    (volume A).toReal < (volume B).toReal := by
  have ha := measure_ne_top_of_subset hab hf
  apply (ENNReal.toReal_lt_toReal ha hf).mpr
  have hm := measure_mono (μ := volume) (union_subset hab hsub)
  rw [measure_union hd ho.measurableSet] at hm
  exact (ENNReal.lt_add_right ha (ho.measure_pos volume hne).ne').trans_le hm

theorem area_unit_disk : (volume (closedBall (0 : Plane) 1)).toReal = Real.pi := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  simp [Real.pi_pos.le]

end CantorRepair
end

section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace CantorRepair

theorem mem_body_of_eventually {u : Plane → ℝ} (hl : LipschitzWith 2 u)
    (hlo : ∀ x, ‖x‖ ≤ u x) {x : Plane}
    (he : ∀ᶠ t : ℝ in atTop, u (t • x) ≤ t) : x ∈ effectiveBody u := by
  let C : ℝ := Real.sqrt (2:ℕ) + ((2:ℝ≥0):ℝ) * Real.sqrt (2:ℕ)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) := tendsto_id.const_div_atTop C
  have hh : x ∈ closure (effectiveBody u) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t,ht,htp,htx⟩ := ((hlim.eventually_lt_const hε).and
      ((eventually_gt_atTop (0:ℝ)).and he)).exists
    have H := normalized_outer hl hlo htp (show x ∈ normalized u t from htx)
    exact mem_thickening_iff.mp ((cthickening_subset_thickening
      (δ₁ := ⟨C/t,div_nonneg hc htp.le⟩) ht _) H)
  simpa only [effectiveBody,closure_closure] using hh

theorem diamond_subset_body {u : Plane → ℝ} (hl : LipschitzWith 2 u)
    (hlo : ∀ x, ‖x‖ ≤ u x) (hhi : ∀ x, u x ≤ |x 0|+|x 1|) :
    diamond ⊆ effectiveBody u := by
  intro x hx
  apply mem_body_of_eventually hl hlo
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply (hhi _).trans
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht,← mul_add]
  exact (mul_le_mul_of_nonneg_left (show |x 0| + |x 1| ≤ 1 from hx) ht).trans_eq (mul_one t)

theorem shortcut {α : ℝ} (hα : 0 < α) (ha : α < 1/3) {u : Plane → ℝ}
    (he : EqOn u (routeDist (repairCorridors α) 0) (repairCorridors α)) :
    u (lattice (fun _ : Fin 2 => 1)) < 2 := by
  let e := α/4
  have hp : 0 < e := by dsimp [e]; linarith
  have hsmall : e < α/2 := by dsimp [e]; linarith
  have he1 : e ≤ 1 := by linarith
  have hm : pt e e ∈ repairCorridors α :=
    fun h => central_gap hα ha (by rw [abs_of_pos hp]; exact hsmall : |e| < α/2) h.1
  have hs : range (Path.segment (0 : Plane) (pt e e)) ⊆ repairCorridors α := by
    rintro _ ⟨t,rfl⟩ h
    apply central_gap hα ha _ h.1
    simp only [Path.segment_apply,AffineMap.lineMap_apply_module,smul_zero,zero_add,
      PiLp.smul_apply,pt_apply_zero,smul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg t.2.1 hp.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hp.le t.2.2) hsmall
  have hz := repairCorridors_zero hα ha
  have hw := lattice_in_corridor hα ha (fun _ : Fin 2 => 1)
  rw [he hw]
  apply lt_of_le_of_lt (routeDist_triangle (corridor_routeLengths_nonempty hα ha hz hm)
    (corridor_routeLengths_nonempty hα ha hm hw))
  have hs' := csInf_le (routeLengths_bddBelow _ _ _)
    (routeLength_of_path _ hs ((pathVariation_segment_le _ _).trans_lt ENNReal.coe_lt_top).ne)
  have hshort : ‖pt e e - (0:Plane)‖ < 2*e := by
    rw [sub_zero]
    have hn : ‖pt e e‖^2 = e^2+e^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,pt_apply_zero,pt_apply_one]
    nlinarith [sq_pos_of_pos hp]
  have hu := corridor_routeDist_le_l1 hα ha hm hw
  have hc (i : Fin 2) : lattice (fun _ : Fin 2 => 1) i = 1 := by simp [lattice]
  rw [hc,hc,pt_apply_zero,pt_apply_one,abs_of_nonneg (sub_nonneg.mpr he1)] at hu
  exact (add_le_add (hs'.trans (pathVariation_segment_real_le _ _)) hu).trans_lt
    (by linarith only [hshort])

theorem lower_area {α : ℝ} (hα : 0 < α) (ha : α < 1/3) {u : Plane → ℝ}
    (hl : LipschitzWith 2 u)
    (he : EqOn u (routeDist (repairCorridors α) 0) (repairCorridors α))
    (hlo : ∀ x, ‖x‖ ≤ u x) (hhi : ∀ x, u x ≤ |x 0|+|x 1|) (hz : u 0 = 0) :
    2 < (volume (effectiveBody u)).toReal := by
  let z := fun _ : Fin 2 => (1:ℤ)
  have hc (i : Fin 2) : lattice z i = 1 := by simp [lattice,z]
  have hne : lattice z ≠ 0 := by
    intro h
    have hh := hc 0
    rw [h] at hh
    simp at hh
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hne) (hlo _)
  have hlt : u (lattice z) < 2 := shortcut hα ha he
  let y := (u (lattice z))⁻¹ • lattice z
  have hy : y ∈ speedPoints u := ⟨z,_,(inv_pos.mpr hp).le,(inv_mul_cancel₀ hp.ne').le,rfl⟩
  let r := (2 + u (lattice z))/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  let d := (1-r)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hcost := eventually_speedPoint hl hlo hz (profile_lattice_subadditive hα ha he)
    hr.le hd hy
  let p := r • y
  have hnot : p ∉ diamond := by
    intro h
    change |p 0| + |p 1| ≤ 1 at h
    have hpc (i : Fin 2) : p i = r/u (lattice z) := by
      simp only [p,y,PiLp.smul_apply,smul_eq_mul,hc,mul_one,div_eq_mul_inv]
    rw [hpc,hpc,abs_of_pos (div_pos hr hp),← add_div] at h
    have h' := (div_le_iff₀ hp).mp h
    dsimp [r] at h'
    linarith
  let U := ball p (d/2) ∩ diamondᶜ
  have hop : IsOpen U := isOpen_ball.inter diamond_closed.isOpen_compl
  have hmem : p ∈ U := ⟨mem_ball_self (by positivity),hnot⟩
  rw [← diamond_area]
  refine area_lt_of_extra_open (diamond_subset_body hl hlo hhi)
    (isCompact_effectiveBody hlo).measure_lt_top.ne hop ⟨p,hmem⟩ ?_
    (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁)
  intro x hx
  apply mem_body_of_eventually hl hlo
  filter_upwards [hcost,eventually_ge_atTop (0:ℝ)] with t ht ht0
  have hb : dist x p < d/2 := hx.1
  have hu := hl.le_add_mul (t • x) (t • p)
  rw [dist_smul₀,Real.norm_of_nonneg ht0] at hu
  norm_num only [NNReal.coe_ofNat] at hu
  change u (t • p) ≤ t * (r+d) at ht
  have htd := mul_le_mul_of_nonneg_left hb.le ht0
  dsimp [d] at ht htd
  linarith only [ht,htd,hu]

end CantorRepair
end

section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace CantorRepair
theorem cantor_global_directional_bound_strong (α : ℝ) (hα : 0 < α) (ha : α < 1/3) :
    ∃ R u v d : ℝ, 0 < R ∧ 0 < u ∧ 0 < v ∧ 0 < d ∧ 0 ≤ R-d ∧ u^2+v^2=1 ∧
      ∀ f : ℝ → Plane, ContinuousOn f (Icc 0 1) →
        MapsTo f (Icc 0 1) (repairCorridors α) →
        eVariationOn f (Icc 0 1) < ⊤ →
        R * (u*(f 1 0-f 0 0) + v*(f 1 1-f 0 1)) ≤
          (R-d)*(eVariationOn f (Icc 0 1)).toReal + R*d := by
  obtain ⟨R,u,v,d,hR,hu,hv,hd,hunit,hblock⟩ := cantor_directional_block_bound α hα ha
  refine ⟨R,u,v,d,hR,hu,hv,hd,?_,hunit,?_⟩
  · have hc : LipschitzWith 1 (fun _ : ℝ => (0 : Plane)) :=
      (LipschitzWith.const _).weaken zero_le_one
    simpa using hblock _ hc (fun _ => repairCorridors_zero hα ha) 0
  intro f hf hroute hfin
  obtain ⟨γ,hγ,hrouteγ,h0,h1⟩ :=
    arclength_global_in_route f zero_le_one hf hfin.ne hroute
  let L := (eVariationOn f (Icc 0 1)).toReal
  let F := fun t : ℝ => u*γ t 0 + v*γ t 1
  have hF : LipschitzWith 1 F := planar_projected_lipschitz hγ hunit
  have hstep (s : ℝ) : F (s+R) - F s ≤ R-d := by
    have hh := hblock γ hγ hrouteγ s
    dsimp [F]
    linarith only [hh]
  have hh := long_drift_from_windows hF hR hd.le (show 0 ≤ L from ENNReal.toReal_nonneg) hstep
  dsimp [F] at hh
  have he : γ L = f 1 := h1
  rw [h0,he] at hh
  nlinarith only [hh]

theorem upper_area {α : ℝ} (hα : 0 < α) (ha : α < 1/3) {u : Plane → ℝ}
    (hl : LipschitzWith 2 u)
    (he : EqOn u (routeDist (repairCorridors α) 0) (repairCorridors α))
    (hlo : ∀ x, ‖x‖ ≤ u x) (hz : u 0 = 0) :
    (volume (effectiveBody u)).toReal < Real.pi := by
  obtain ⟨R,a,b,d,hR,_,_,hd,hRd,hunit,hbound⟩ :=
    cantor_global_directional_bound_strong α hα ha
  have hclosed : IsClosed (effectiveBody u) := isClosed_closure
  have hbound' (x : Plane) : R * (a*x 0 + b*x 1) ≤ (R-d)*u x + R*d := by
    apply (repairCorridors_dense hα ha).induction
      (P := fun y : Plane => R * (a*y 0 + b*y 1) ≤ (R-d)*u y + R*d) _ _ x
    · intro y hy
      rw [he hy]
      have hh := repair_directional_bound_infs hR hRd hbound 0 y
        (corridor_routeLengths_nonempty hα ha (repairCorridors_zero hα ha) hy)
      simpa [routeDist] using hh
    · exact isClosed_le (continuous_const.mul
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous)))
        ((continuous_const.mul hl.continuous).add continuous_const)
  let r := 1-d/(2*R)
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < 2*R)).mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self 1 (by positivity)
  have hrr : R*r = R-d/2 := by
    dsimp [r]
    field_simp
  have hnot : pt a b ∉ effectiveBody u := by
    intro hmem
    have hh := eventually_smul_effectiveBody_subset_normalized hl hlo hz
      (profile_lattice_subadditive hα ha he) hr hr1
    obtain ⟨t,ht,hbig⟩ := (hh.and (eventually_gt_atTop (2*R))).exists
    have hcost : u (t • (r • pt a b)) ≤ t := ht ⟨pt a b,hmem,rfl⟩
    have hineq := (hbound' (t • (r • pt a b))).trans
      (add_le_add (mul_le_mul_of_nonneg_left hcost hRd) le_rfl)
    simp only [PiLp.smul_apply,smul_eq_mul,pt_apply_zero,pt_apply_one] at hineq
    have hEq : R*(a*(t*(r*a))+b*(t*(r*b))) = t*(R-d/2) := by
      calc
        _ = t * (R*r) * (a^2+b^2) := by ring
        _ = _ := by rw [hunit,mul_one,hrr]
    rw [hEq] at hineq
    nlinarith only [hineq,mul_lt_mul_of_pos_right hbig hd]
  have hp : pt a b ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    have hn : ‖pt a b‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,pt_apply_zero,pt_apply_one,hunit]
    nlinarith
  have hn : ¬ ball (0 : Plane) 1 ⊆ effectiveBody u := by
    intro h
    apply hnot
    apply closure_minimal h hclosed
    rwa [closure_ball _ one_ne_zero]
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hn
  rw [← area_unit_disk]
  exact area_lt_of_extra_open (body_subset_ball hlo) measure_closedBall_lt_top.ne
    (isOpen_ball.inter hclosed.isOpen_compl) ⟨x,hx,hx'⟩
    (fun _ h => ball_subset_closedBall h.1) (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁)

end CantorRepair
end

open Set MeasureTheory Filter Metric
open scoped Topology
namespace CantorRepair

theorem intervals_agree (α : ℝ) (n : ℕ) :
    OMA.S_mo_511452.intervals α n = intervals α n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OMA.S_mo_511452.intervals,intervals,ih]

theorem periodic_agree (α : ℝ) :
    OMA.S_mo_511452.periodicCantor α = unitPeriodize (baseCantor α) := by
  ext x
  simp only [OMA.S_mo_511452.periodicCantor,unitPeriodize,baseCantor,stageSet,
    mem_iInter,mem_ofPred_eq,intervals_agree]

theorem corridors_agree (α : ℝ) : OMA.S_mo_511452.corridors α = repairCorridors α := by
  ext x
  simp only [OMA.S_mo_511452.corridors,periodic_agree,repairCorridors,
    mem_ofPred_eq,Fin.exists_fin_two]
  tauto

theorem radius_agree (α : ℝ) :
    OMA.S_mo_511452.intrinsicRadius α = routeDist (repairCorridors α) 0 := by
  funext x
  unfold OMA.S_mo_511452.intrinsicRadius routeDist routeLengths
  rw [corridors_agree]

end CantorRepair
open CantorRepair

theorem OMA.solution : type_of% @OMA.S_mo_511452.main := by
  intro α hα ha
  obtain ⟨u,hl,he,hlo,hhi⟩ := exists_corridorProfile hα ha
  refine ⟨u,2,hl,by rw [radius_agree,corridors_agree]; exact he,?_⟩
  have hz : u 0 = 0 := le_antisymm (by simpa using hhi 0) (by simpa using hlo 0)
  refine ⟨(volume (effectiveBody u)).toReal / Real.pi, ?_, ?_, ?_⟩
  · exact (div_lt_div_iff_of_pos_right Real.pi_pos).mpr (lower_area hα ha hl he hlo hhi hz)
  · exact (div_lt_one Real.pi_pos).mpr (upper_area hα ha hl he hlo hz)
  · have hlim := tendsto_ratio hlo (volume_limit hl hlo fun _ hr hr1 =>
      eventually_smul_effectiveBody_subset_normalized hl hlo hz
        (profile_lattice_subadditive hα ha he) hr hr1)
    rw [area_unit_disk] at hlim
    simpa only [Measure.addHaar_closedBall_eq_addHaar_ball] using hlim
