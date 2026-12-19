import OMAStatements.S_arxiv_2608_28770

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

open Cardinal

variable {a : ℝ} (ha : 0 < a) (hb : a < 1/2)
include ha hb

lemma dustCompact : IsCompact (range (cantorFunction a)) := by
  apply isCompact_range
  apply continuous_tsum (f := fun n f => cantorFunctionAux a f n) _
    (summable_geometric_of_lt_one ha.le (by linarith : a < 1))
  · intro n f
    cases h : f n <;> simp [h, abs_of_pos ha]
    positivity
  · intro n
    exact (continuous_of_discreteTopology (f := fun b : Bool => cond b (a^n) 0)).comp
      (continuous_apply n)

lemma dustNull : volume (range (cantorFunction a)) = 0 := by
  let s := range (cantorFunction a)
  let T := fun (b x : ℝ) => b + a*x
  have ht (b) : LipschitzWith (⟨a, ha.le⟩ : ℝ≥0) (T b) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [T, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha]
    exact le_rfl
  have hs := (dustCompact ha hb).measure_lt_top (μ := volume)
  have ht' (b) : volume.real (T b '' s) ≤ a * volume.real s := by
    have H := (ht b).hausdorffMeasure_image_le (d := 1) zero_le_one s
    rw [hausdorffMeasure_real, ENNReal.rpow_one] at H
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hs.ne) H).trans
      (by rw [ENNReal.toReal_mul]; exact le_rfl)
  have hsub : s ⊆ (T 0 '' s) ∪ (T 1 '' s) := by
    rintro _ ⟨f, rfl⟩
    rw [cantorFunction_succ f ha.le (by linarith : a < 1)]
    cases hf : f 0
    · exact Or.inl ⟨_, mem_range_self _, rfl⟩
    · exact Or.inr ⟨_, mem_range_self _, rfl⟩
  have hfin (b) := ((dustCompact ha hb).image (ht b).continuous).measure_lt_top (μ := volume)
  have H := (measureReal_mono (μ := volume) hsub
    (measure_union_lt_top (hfin 0) (hfin 1)).ne).trans
    ((measureReal_union_le _ _).trans (add_le_add (ht' 0) (ht' 1)))
  by_contra hn
  have hp : 0 < volume.real s := ENNReal.toReal_pos hn hs.ne
  nlinarith

lemma dustBound (f : ℕ → Bool) : cantorFunction a f ∈ Icc (0:ℝ) 2 := by
  have h1 : a < 1 := by linarith
  constructor
  · exact tsum_nonneg fun _ => cantorFunctionAux_nonneg ha.le
  · apply le_trans (cantorFunction_le (g := fun _ => true) ha.le h1 (fun _ _ => rfl))
    simp only [cantorFunction, cantorFunctionAux, cond_true, tsum_geometric_of_lt_one ha.le h1]
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith

lemma dust_sep (f g : ℕ → Bool) (n : ℕ) (h : ∀ i < n, f i = g i) (hne : f n ≠ g n) :
    (1-2*a) * a^n ≤ |cantorFunction a f - cantorFunction a g| := by
  have h1 : a < 1 := by linarith
  induction n generalizing f g with
  | zero =>
    obtain ⟨hf, hf'⟩ := dustBound ha hb (fun n => f (n+1))
    obtain ⟨hg, hg'⟩ := dustBound ha hb (fun n => g (n+1))
    rw [cantorFunction_succ f ha.le h1, cantorFunction_succ g ha.le h1, pow_zero, mul_one,
      le_abs]
    cases hF : f 0 <;> cases hG : g 0 <;> simp_all only [cond_false, cond_true, ne_eq,
      not_true_eq_false] <;> first | left; nlinarith | right; nlinarith
  | succ n ih =>
    have H := ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h _ (by omega)) hne
    rw [cantorFunction_succ f ha.le h1, cantorFunction_succ g ha.le h1, h 0 (by omega),
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos ha, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left H ha.le]

end Curve
namespace Curve

def bits (f : ℕ → Bool) : ℕ → Fin 2 := fun n => cond (f n) 1 0

lemma bits_surj : Function.Surjective bits := by
  intro g
  refine ⟨fun n => decide (g n = 1), ?_⟩
  funext n
  change (cond (decide (g n = 1)) (1 : Fin 2) 0) = g n
  generalize g n = i
  fin_cases i <;> decide
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

open Cardinal

lemma bits_eq (f g : ℕ → Bool) {n : ℕ} (h : ∀ i < n, f i = g i) :
    |Real.ofDigits (bits f) - Real.ofDigits (bits g)| ≤ (1/2:ℝ)^n := by
  have H := Real.abs_ofDigits_sub_ofDigits_le
    (show ∀ i < n, bits f i = bits g i from fun i hi => by simp [bits, h i hi])
  simpa [one_div] using H

lemma dustDim {a : ℝ} (ha : 0 < a) (hb : a < 1/2)
    (s : ℝ≥0) (hs : 0 < s) (he : a ^ (s:ℝ) = 1/2) :
    (s:ℝ≥0∞) ≤ dimH (range (cantorFunction a)) := by
  have hg : 0 < 1-2*a := by linarith
  let K : ℝ≥0 := ⟨((1-2*a)^(s:ℝ))⁻¹, by positivity⟩
  let F := fun x => Real.ofDigits (bits (Function.invFun (cantorFunction a) x))
  have hf (f : ℕ → Bool) : F (cantorFunction a f) = Real.ofDigits (bits f) := by
    unfold F
    rw [Function.leftInverse_invFun (cantorFunction_injective ha hb) f]
  have hF : HolderOnWith K s F (range (cantorFunction a)) := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    rw [hf, hf, edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg s.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, Real.dist_eq]
    by_cases h : f = g
    · subst g
      rw [sub_self, abs_zero]
      positivity
    have hn : ∃ n, f n ≠ g n := Function.ne_iff.mp h
    let n := Nat.find hn
    have heq : ∀ i < n, f i = g i := fun i hi => not_ne_iff.mp (Nat.find_min hn hi)
    apply (bits_eq f g heq).trans
    have hsep := dust_sep ha hb f g n heq (Nat.find_spec hn)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity) hsep s.coe_nonneg) K.coe_nonneg)
    rw [Real.mul_rpow hg.le (pow_nonneg ha.le _), ← Real.rpow_natCast_mul ha.le,
      mul_comm (n:ℝ), Real.rpow_mul_natCast ha.le, he]
    change _ ≤ ((1-2*a)^(s:ℝ))⁻¹ * _
    rw [inv_mul_cancel_left₀ (by positivity)]
  have him : Icc (0:ℝ) 1 ⊆ F '' range (cantorFunction a) := by
    intro x hx
    obtain ⟨g, _, hg'⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) hx
    obtain ⟨f, rfl⟩ := bits_surj g
    exact ⟨_, mem_range_self f, (hf f).trans hg'⟩
  have hi : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one)]
    simp
  have H := (dimH_mono him).trans (hF.dimH_image_le hs)
  rw [hi, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_pos.mpr hs).ne')
    (Or.inl ENNReal.coe_ne_top), one_mul] at H
  exact H

theorem compact_null_above {t : ℝ≥0∞} (ht : t < 1) :
    ∃ s : Set ℝ, IsCompact s ∧ volume s = 0 ∧ t < dimH s := by
  obtain ⟨s, hts, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have hpos := ENNReal.coe_pos.mp (bot_le.trans_lt hts)
  have h1 : s < 1 := by exact_mod_cast hs
  have hp : 0 < (s:ℝ) := hpos
  have hlt : (s:ℝ) < 1 := h1
  let a := (1/2:ℝ)^((s:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1/2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (one_lt_inv₀ hp |>.mpr hlt)
  exact ⟨_, dustCompact ha hb, dustNull ha hb,
    hts.trans_le (dustDim ha hb s hpos (Real.rpow_inv_rpow (by norm_num) hp.ne'))⟩
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

structure Weight (w : ℝ → ℝ) : Prop where
  meas : Measurable w
  pos : ∀ᵐ x ∂volume, 0 < w x
  nn : ∀ x, 0 ≤ w x
  one : ∀ x, w x ≤ 1

theorem makeWeight (ε : ℝ → ℕ → ℝ) (he : ∀ r > 0, ∀ k, 0 < ε r k) :
    ∃ w, Weight w ∧ ∀ c d : ℝ, c < d → ∀ k : ℕ, ∃ q r : ℝ,
      c < q ∧ 0 < r ∧ r ≤ 1 ∧ q + r < d ∧ ∀ x ∈ Icc q (q+r), w x ≤ ε r k := by
  obtain ⟨e, hs⟩ := exists_surjective_nat (ℚ × ℕ × ℕ)
  let q := fun i => ((e i).1 : ℝ)
  let r := fun i : ℕ => min ((1/2 : ℝ)^i) (1 / (((e i).2.1 : ℝ) + 1))
  have hr (i) : 0 < r i := by unfold r; positivity
  let J := fun i => Icc (q i) (q i + r i)
  have hsum : (∑' i, volume (J i)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal 2) ENNReal.ofReal_ne_top
    rw [← tsum_geometric_two, ENNReal.ofReal_tsum_of_nonneg
      (fun i => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [show J i = _ from rfl, Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  let u := fun (i : ℕ) (x : ℝ) => if x ∈ J i then min 1 (ε (r i) (e i).2.2) else 1
  have hu (i x) : 0 < u i x := by
    unfold u
    split
    · exact lt_min one_pos (he _ (hr i) _)
    · exact one_pos
  have hb (x) : BddBelow (range fun i => u i x) :=
    ⟨0, forall_mem_range.mpr fun i => (hu i x).le⟩
  let w := fun x => ⨅ i, u i x
  have hw (i x) : w x ≤ u i x := ciInf_le (hb x) i
  refine ⟨w, ⟨?_, ?_, fun x => le_ciInf fun i => (hu i x).le, ?_⟩, ?_⟩
  · exact Measurable.iInf fun i =>
      Measurable.ite measurableSet_Icc measurable_const measurable_const
  · filter_upwards [ae_finite_setOfPred_mem hsum] with x hx
    obtain ⟨j, _, hj⟩ := (insert 0 hx.toFinset).exists_min_image (fun i => u i x)
      ⟨0, Finset.mem_insert_self _ _⟩
    refine (hu j x).trans_le (le_ciInf fun i => ?_)
    by_cases hi : x ∈ J i
    · exact hj i (Finset.mem_insert_of_mem (hx.mem_toFinset.mpr hi))
    · have huj : u j x ≤ 1 := by unfold u; split <;> simp
      simpa only [u, if_neg hi] using huj
  · intro x
    apply (hw 0 x).trans
    unfold u
    split <;> simp
  · intro c d hcd k
    obtain ⟨p, hcp, hpd⟩ := exists_rat_btwn hcd
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hpd)
    obtain ⟨i, hi⟩ := hs (p, m, k)
    have hq : q i = p := by simp [q, hi]
    refine ⟨q i, r i, hq.symm ▸ hcp, hr i, (min_le_left _ _).trans
      (pow_le_one₀ (by norm_num) (by norm_num)), ?_, ?_⟩
    · rw [hq, add_comm, ← lt_sub_iff_add_lt]
      exact lt_of_le_of_lt (min_le_right _ _) (by simpa only [hi] using hm)
    · intro x hx
      apply (hw i x).trans
      rw [show u i x = min 1 (ε (r i) (e i).2.2) from if_pos hx]
      exact (min_le_right _ _).trans (by rw [hi])
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

def prim (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, h t

variable {w : ℝ → ℝ}

lemma Weight.int (h : Weight w) (a b : ℝ) : IntervalIntegrable w volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun h.meas.aestronglyMeasurable ?_
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h.nn x), abs_one] using h.one x

lemma prim_sub (h : ∀ a b, IntervalIntegrable w volume a b) (x y : ℝ) :
    prim w x - prim w y = ∫ t in y..x, w t := by
  unfold prim
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (h _ _) (h _ _)])

lemma Weight.mono (h : Weight w) : StrictMono (prim w) := by
  intro x y hxy
  rw [← sub_pos, prim_sub h.int, intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall h.nn) (h.int _ _)]
  refine ⟨hxy, lt_of_lt_of_le ((show 0 < volume (Ioc x y) by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))) (measure_mono_ae ?_)⟩
  filter_upwards [h.pos] with z hz hz'
  exact ⟨hz.ne', hz'⟩

lemma Weight.lip (h : Weight w) : LipschitzWith 1 (prim w) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, prim_sub h.int, NNReal.coe_one, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nn t)]
  exact h.one t

lemma Weight.gint (h : Weight w) (a b : ℝ) : IntervalIntegrable (prim w) volume a b :=
  h.lip.continuous.intervalIntegrable a b

lemma Weight.der (h : Weight w) (x : ℝ) : HasDerivAt (prim (prim w)) (prim w x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.gint _ _)
    (h.lip.continuous.stronglyMeasurableAtFilter _ _) h.lip.continuous.continuousAt

lemma Weight.cont (h : Weight w) : Continuous (prim (prim w)) :=
  continuous_iff_continuousAt.mpr fun x => (h.der x).continuousAt

lemma Weight.conv (h : Weight w) : StrictConvexOn ℝ (Icc 0 1) (prim (prim w)) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) h.cont.continuousOn
  rw [show deriv (prim (prim w)) = prim w from funext fun x => (h.der x).deriv]
  exact h.mono.strictMonoOn _

lemma Weight.bound (h : Weight w) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖prim w x‖ ≤ 1 := by
  have H := h.lip.dist_le_mul x 0
  have hz : prim w 0 = 0 := by simp [prim]
  rw [hz, dist_zero_right, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero,
    abs_of_nonneg hx.1] at H
  exact H.trans hx.2

lemma Weight.graphLip (h : Weight w) : LipschitzOnWith 1 (prim (prim w)) (Icc 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, prim_sub h.gint, NNReal.coe_one, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => h.bound ?_
  exact ⟨(le_min hy.1 hx.1).trans ht.1.le, ht.2.trans (max_le hy.2 hx.2)⟩

lemma Weight.flat (h : Weight w) {q r δ x : ℝ} (hr : r ≤ 1) (hd : 0 < δ)
    (hw : ∀ t ∈ Icc q (q+r), w t ≤ δ) (hx : x ∈ Icc q (q+r)) :
    |prim (prim w) x - prim (prim w) q - prim w q * (x - q)| ≤ δ := by
  have hsub (y : ℝ) (hy : y ∈ uIoc q x) : y ∈ Icc q (q+r) := by
    rw [uIoc_of_le hx.1] at hy
    exact ⟨hy.1.le, hy.2.trans hx.2⟩
  rw [prim_sub h.gint, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (h.gint _ _) intervalIntegrable_const, ← Real.norm_eq_abs]
  have hle (z : ℝ) (hz : z ∈ Icc q (q+r)) : δ * |z - q| ≤ δ :=
    mul_le_of_le_one_right hd.le (by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2])
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_) (hle x hx)
  intro t ht
  have ht' := hsub t ht
  rw [prim_sub h.int]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_) (hle t ht')
  intro z hz
  rw [uIoc_of_le ht'.1] at hz
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nn z)]
  exact hw z ⟨hz.1.le, hz.2.trans ht'.2⟩
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

open Finset

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {z : ℕ → X → ℂ} {s : Set X} {N : ℕ}

lemma square_sum (u : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (u i * conj (u j)).re) =
      ‖∑ i ∈ Finset.range n, u i‖ ^ 2 := by
  simp_rw [← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma square_big (u : ℕ → ℂ) (n : ℕ)
    (h : ∀ i ∈ Finset.range n, ‖u i - 1‖ ≤ 1/2) :
    ((n : ℝ) / 2)^2 ≤ ‖∑ i ∈ Finset.range n, u i‖ ^ 2 := by
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have h' : ∀ i ∈ Finset.range n, (1:ℝ)/2 ≤ (u i).re := by
    intro i hi
    have H : (1 - u i).re ≤ 1/2 := (Complex.re_le_norm (1 - u i)).trans (by rw [norm_sub_rev]; exact h i hi)
    rw [Complex.sub_re, Complex.one_re] at H
    linarith
  simpa [div_eq_mul_inv] using Finset.sum_le_sum h'

theorem fejer_pair (hs : MeasurableSet s) {r : ℝ} (hr : 0 < r)
    (hm : r ≤ μ.real s) (hm' : μ.real univ ≤ 2)
    (hn : 16 / r < (N : ℝ))
    (hi : ∀ i j, Integrable (fun x => z i x * conj (z j x)) μ)
    (hu : ∀ i x, ‖z i x‖ = 1)
    (hz : ∀ x ∈ s, ∀ i ∈ Finset.range N, ‖z i x - 1‖ ≤ 1/2) :
    ∃ i j : ℕ, i ≠ j ∧ r / 8 < ‖∫ x, z i x * conj (z j x) ∂μ‖ := by
  let p := fun i j x => (z i x * conj (z j x)).re
  let F := fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, p i j x
  have hp (i j) : Integrable (p i j) μ := (hi i j).re
  have hp' (i) : Integrable (fun x => ∑ j ∈ Finset.range N, p i j x) μ :=
    integrable_finsetSum _ fun j _ => hp i j
  have hF : Integrable F μ := integrable_finsetSum _ fun i _ => hp' i
  have hsquare (x) : F x = ‖∑ i ∈ Finset.range N, z i x‖^2 := square_sum (fun i => z i x) N
  have hlow : r * ((N:ℝ)/2)^2 ≤ ∫ x, F x ∂μ := by
    apply le_trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    refine le_trans ?_ (integral_mono_measure (μ := μ.restrict s) Measure.restrict_le_self
      (Eventually.of_forall fun x => by change 0 ≤ F x; rw [hsquare]; positivity) hF)
    exact setIntegral_ge_of_const_le (f := F) (c := ((N:ℝ)/2)^2) hs (measure_ne_top _ _)
      (fun x hx => by rw [hsquare]; exact square_big (fun i => z i x) N (hz x hx)) hF.integrableOn
  by_contra! h
  have hentry (i j : ℕ) :
      (∫ x, p i j x ∂μ) ≤ (if i = j then (2:ℝ) else 0) + r/8 := by
    by_cases hij : i = j
    · subst j
      have hdiag : p i i = fun _ => 1 := by
        funext x
        simp only [p, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_re]
      rw [hdiag, integral_const, smul_eq_mul, mul_one, if_pos rfl]
      linarith
    · rw [if_neg hij, zero_add]
      change (∫ x, RCLike.re (z i x * conj (z j x)) ∂μ) ≤ _
      rw [integral_re (hi i j)]
      exact (Complex.re_le_norm _).trans (h i j hij)
  have hrow (i : ℕ) (hi' : i ∈ Finset.range N) :
      (∫ x, ∑ j ∈ Finset.range N, p i j x ∂μ) ≤ 2 + N * (r/8) := by
    rw [integral_finsetSum _ (fun j _ => hp i j)]
    apply le_trans (Finset.sum_le_sum fun j _ => hentry i j)
    simp [Finset.sum_add_distrib, hi']
  unfold F at hlow
  rw [integral_finsetSum _ (fun i _ => hp' i)] at hlow
  have htotal := hlow.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at htotal
  have hN : (0:ℝ) < N := lt_trans (by positivity) hn
  have H : _ := mul_lt_mul_of_pos_left ((div_lt_iff₀ hr).mp hn) hN
  nlinarith

end
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pt (f : ℝ → ℝ) (x : ℝ) : Plane := !₂[x, f x]

variable {f : ℝ → ℝ} {s : Set ℝ} {c d q r : ℝ}

lemma ptLip (hf : LipschitzOnWith 1 f s) : LipschitzOnWith 2 (pt f) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h := hf.dist_le_mul x hx y hy
  rw [NNReal.coe_one, one_mul] at h
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  constructor
  · positivity
  · change dist x y ^ 2 + dist (f x) (f y) ^ 2 ≤ ((↑(2 : ℝ≥0) : ℝ) * dist x y)^2
    norm_num
    nlinarith [dist_nonneg (x := f x) (y := f y)]

lemma ptAnti (f : ℝ → ℝ) : AntilipschitzWith 1 (pt f) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact PiLp.dist_apply_le (pt f x) (pt f y) 0

lemma graphCompact (hf : LipschitzOnWith 1 f (Icc c d)) :
    IsCompact (graphOver f (Icc c d)) :=
  isCompact_Icc.image_of_continuousOn (ptLip hf).continuousOn

lemma graphUpper (hf : LipschitzOnWith 1 f (Icc c d)) (h : d - c ≤ 1) :
    Measure.hausdorffMeasure 1 (graphOver f (Icc c d)) ≤ 2 := by
  apply le_trans ((ptLip hf).hausdorffMeasure_image_le (d := 1) zero_le_one)
  rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one]
  have H : ENNReal.ofReal (d-c) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal h
  simpa using mul_le_mul_right H (↑(2:ℝ≥0) : ℝ≥0∞)

def arc (f : ℝ → ℝ) (c d : ℝ) : Measure Plane :=
  (Measure.hausdorffMeasure 1).restrict (graphOver f (Icc c d))

lemma arcFinite (hf : LipschitzOnWith 1 f (Icc c d)) (h : d - c ≤ 1) :
    IsFiniteMeasure (arc f c d) :=
  isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top (by norm_num) (graphUpper hf h))

lemma arcUpper (hf : LipschitzOnWith 1 f (Icc c d)) (h : d - c ≤ 1) :
    (arc f c d).real univ ≤ 2 := by
  rw [Measure.real_def, arc, Measure.restrict_apply_univ]
  simpa using ENNReal.toReal_mono (by norm_num) (graphUpper hf h)

lemma arcLower (hf : LipschitzOnWith 1 f (Icc c d)) (h : d - c ≤ 1)
    (hr : 0 < r) (hsub : Icc q (q+r) ⊆ Icc c d) :
    r ≤ (arc f c d).real (graphOver f (Icc q (q+r))) := by
  let _ := arcFinite hf h
  have H := (ptAnti f).le_hausdorffMeasure_image (d := 1) zero_le_one (Icc q (q+r))
  rw [hausdorffMeasure_real, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.coe_one, ENNReal.rpow_one, one_mul] at H
  have hm : ENNReal.ofReal r ≤ arc f c d (graphOver f (Icc q (q+r))) := by
    rw [arc, Measure.restrict_apply' (graphCompact hf).measurableSet,
      inter_eq_left.mpr (show graphOver f (Icc q (q+r)) ⊆ graphOver f (Icc c d) from image_mono hsub)]
    exact H
  simpa [Measure.real_def, hr.le] using ENNReal.toReal_mono (measure_ne_top _ _) hm
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

def phase (m b L : ℝ) (i : ℕ) (x : Plane) : ℂ :=
  Complex.exp (Complex.I * ((-2 * Real.pi * i * L * (x 1 - m * x 0 - b) : ℝ) : ℂ))

def normal (m t : ℝ) : Plane := !₂[-m*t, t]

lemma phase_unit (m b L : ℝ) (i : ℕ) (x : Plane) : ‖phase m b L i x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma phase_integrable (μ : Measure Plane) [IsFiniteMeasure μ] (m b L : ℝ) (i j : ℕ) :
    Integrable (fun x => phase m b L i x * conj (phase m b L j x)) μ := by
  have hc (k : ℕ) : Continuous (phase m b L k) := by
    unfold phase
    fun_prop
  apply Integrable.of_bound ((hc i).mul (Complex.continuous_conj.comp (hc j))).aestronglyMeasurable 1
  filter_upwards with x
  simp [Function.comp_def, phase_unit]

lemma phase_norm (f : ℝ → ℝ) (c d m b L : ℝ) (i j : ℕ) :
    ‖∫ x, phase m b L i x * conj (phase m b L j x) ∂arc f c d‖ =
    ‖arclengthFT (graphOver f (Icc c d)) (normal m (((i:ℝ)-j)*L))‖ := by
  let t := ((i:ℝ)-j)*L
  let a := Complex.exp (Complex.I * ((2 * Real.pi * t * b : ℝ) : ℂ))
  have ha : ‖a‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have H (x : Plane) : phase m b L i x * conj (phase m b L j x) =
      a * Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * ((inner ℝ x (normal m t) : ℝ) : ℂ)) := by
    have he : inner ℝ x (normal m t) = -m*t*x 0 + t*x 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [normal]
    unfold phase a
    rw [he, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold t
    push_cast
    simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_neg, map_ofNat]
    ring
  simp_rw [H]
  rw [integral_const_mul, norm_mul, ha, one_mul]
  rfl

lemma normal_large {i j : ℕ} (hij : i ≠ j) (m L : ℝ) (hL : 0 < L) :
    L ≤ ‖normal m (((i:ℝ)-j)*L)‖ := by
  have h : (1:ℝ) ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith : (1:ℝ) ≤ -((i:ℝ)-j)) (neg_le_abs _)
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith : (1:ℝ) ≤ (i:ℝ)-j) (le_abs_self _)
  apply le_trans _ (PiLp.norm_apply_le _ 1)
  change L ≤ ‖((i:ℝ)-j)*L‖
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL]
  exact le_mul_of_one_le_left hL.le h

lemma phase_close {N i : ℕ} {m b L : ℝ} {x : Plane} (hl : 0 < L)
    (hi : i ∈ Finset.range N)
    (hx : |x 1 - m*x 0 - b| ≤ (1/2) / (2 * Real.pi * N * L)) :
    ‖phase m b L i x - 1‖ ≤ 1/2 := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  have hi' := Finset.mem_range.mp hi
  have hn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi'
  rw [Real.norm_eq_abs, neg_mul, neg_mul, neg_mul, neg_mul, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (i:ℝ) * L)]
  apply le_trans _ ((le_div_iff₀' (by positivity)).mp hx)
  gcongr

lemma large_at_flat_patch {f : ℝ → ℝ} {c d q r m b L : ℝ} {N : ℕ}
    (hf : LipschitzOnWith 1 f (Icc c d)) (h : d-c ≤ 1)
    (hr : 0 < r) (hsub : Icc q (q+r) ⊆ Icc c d)
    (hn : 16/r < (N:ℝ)) (hl : 0 < L)
    (hflat : ∀ y ∈ Icc q (q+r), |f y - m*y - b| ≤ (1/2) / (2 * Real.pi * N * L)) :
    ∃ ξ : Plane, L ≤ ‖ξ‖ ∧ r/8 < ‖arclengthFT (graphOver f (Icc c d)) ξ‖ := by
  let _ := arcFinite hf h
  have hs := (graphCompact (hf.mono hsub)).measurableSet
  obtain ⟨i, j, hij, hp⟩ := fejer_pair hs hr (arcLower hf h hr hsub) (arcUpper hf h) hn
    (phase_integrable _ m b L) (phase_unit m b L) (by
      rintro _ ⟨y, hy, rfl⟩ i hi
      exact phase_close hl hi (hflat y hy))
  rw [phase_norm] at hp
  exact ⟨_, normal_large hij m L hl, hp⟩
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

def NoDecay (f : ℝ → ℝ) : Prop :=
  ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ∀ α : ℝ, 0 < α →
    ∀ C R : ℝ, ∃ ξ : Plane, R ≤ ‖ξ‖ ∧
      C < ‖ξ‖ ^ α * ‖arclengthFT (graphOver f (Icc c d)) ξ‖

lemma chooseScales (r : ℝ) (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    (0 < r → ∃ (N : ℕ) (L : ℝ), 16/r < (N:ℝ) ∧ 1 < L ∧ k < L ∧
      (k:ℝ) / (r/8) < L ^ (1 / ((k:ℝ)+1)) ∧ δ = (1/2) / (2 * Real.pi * N * L)) := by
  by_cases hr : 0 < r
  · obtain ⟨N, hn⟩ := exists_nat_gt (16/r)
    have hn' : 0 < (N:ℝ) := lt_trans (by positivity) hn
    obtain ⟨L, ⟨hl, hk⟩, hp⟩ := (((eventually_gt_atTop (1:ℝ)).and (eventually_gt_atTop (k:ℝ))).and
      ((tendsto_rpow_atTop (show 0 < 1 / ((k:ℝ)+1) by positivity)).eventually_gt_atTop
        ((k:ℝ)/(r/8)))).exists
    exact ⟨(1/2) / (2 * Real.pi * N * L), by positivity, fun _ => ⟨N, L, hn, hl, hk, hp, rfl⟩⟩
  · exact ⟨1, one_pos, fun h => (hr h).elim⟩

theorem exists_curve : ∃ w, Weight w ∧ NoDecay (prim (prim w)) := by
  choose ε he hs using chooseScales
  obtain ⟨w, hw, hw'⟩ := makeWeight ε (fun r _ k => he r k)
  refine ⟨w, hw, ?_⟩
  intro c d hc hcd hd α hα C R
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max C R) (1/α))
  obtain ⟨hCR, hkα⟩ := max_lt_iff.mp hk
  obtain ⟨hC, hR⟩ := max_lt_iff.mp hCR
  obtain ⟨q, r, hcq, hr, hr1, hqd, hwflat⟩ := hw' c d hcd k
  obtain ⟨N,L,hn,hL,hkL,hkpow,hδ⟩ := hs r k hr
  let f := prim (prim w)
  let m := prim w q
  have hf : LipschitzOnWith 1 f (Icc c d) := hw.graphLip.mono (Icc_subset_Icc hc hd)
  obtain ⟨ξ, hξ, hft⟩ := large_at_flat_patch (m := m) (b := f q - m*q) hf
    (by linarith) hr (Icc_subset_Icc hcq.le hqd.le) hn (zero_lt_one.trans hL) (by
      intro y hy
      rw [← hδ, show f y - m*y - (f q - m*q) = f y - f q - m * (y - q) by ring]
      exact hw.flat hr1 (he r k) hwflat hy)
  have ha : 1 / ((k:ℝ)+1) ≤ α := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hα).mp hkα]
  have hb := hkpow.trans_le ((Real.rpow_le_rpow_of_exponent_le hL.le ha).trans
    (Real.rpow_le_rpow (zero_lt_one.trans hL).le hξ hα.le))
  refine ⟨ξ, (hR.trans hkL).le.trans hξ, hC.trans ?_⟩
  exact ((div_lt_iff₀ (by positivity : 0 < r/8)).mp hb).trans_le
    (mul_le_mul_of_nonneg_left hft.le (by positivity))

theorem curve_with_decay_failure :
    ∃ f : ℝ → ℝ, StrictConvexOn ℝ (Icc 0 1) f ∧
      LipschitzOnWith 1 f (Icc 0 1) ∧ NoDecay f := by
  obtain ⟨w, hw, h⟩ := exists_curve
  exact ⟨_, hw.conv, hw.graphLip, h⟩
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

def axes (p : Plane) : ℝ × ℝ := (p 0, p 1)

theorem axes_volume : MeasurePreserving axes volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

def vert (y : ℝ) : Plane := !₂[0, y]

lemma vert_anti : AntilipschitzWith 1 vert := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact PiLp.dist_apply_le (vert x) (vert y) 1

lemma vert_cont : Continuous vert := by
  unfold vert
  fun_prop

lemma vertical_null {s : Set ℝ} (hs : IsCompact s) (h0 : volume s = 0)
    {f : ℝ → ℝ} (hf : Continuous f) (I : Set ℝ) :
    volume (vert '' s + graphOver f I) = 0 := by
  let U := (fun p : ℝ × ℝ => p.2 - f p.1) ⁻¹' s
  have hu : MeasurableSet U :=
    hs.measurableSet.preimage (continuous_snd.sub (hf.comp continuous_fst)).measurable
  have hv (x : ℝ) : volume (Prod.mk x ⁻¹' U) = 0 :=
    ((measurePreserving_sub_right volume (f x)).measure_preimage
      hs.measurableSet.nullMeasurableSet).trans h0
  have hU : volume U = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hu]
    simp [hv]
  apply measure_mono_null _ ((axes_volume.measure_preimage hu.nullMeasurableSet).trans hU)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, _, rfl⟩, rfl⟩
  change y + f x - f (0+x) ∈ s
  simpa using hy

theorem one_le_T {f : ℝ → ℝ} (hf : Continuous f) (I : Set ℝ) :
    1 ≤ T (graphOver f I) := by
  apply le_sInf
  intro t ht
  by_contra! h
  obtain ⟨s, hs, h0, hdim⟩ := compact_null_above h
  have H := ht (vert '' s) (hs.image vert_cont) (hdim.trans_le (vert_anti.le_dimH_image s))
  exact H.ne' (vertical_null hs h0 hf I)

theorem curve_partial :
    ∃ f : ℝ → ℝ, StrictConvexOn ℝ (Icc 0 1) f ∧
      LipschitzOnWith 1 f (Icc 0 1) ∧ 1 ≤ T (graphOver f (Icc 0 1)) ∧ NoDecay f := by
  obtain ⟨w, hw, h⟩ := exists_curve
  exact ⟨_, hw.conv, hw.graphLip, one_le_T hw.cont _, h⟩
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

def good (g : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  Icc 0 1 ∩ ⋂ u ∈ Icc (0:ℝ) 1, {x | c*u ≤ g (x+u) - g x}

variable {w : ℝ → ℝ} {c : ℝ}

lemma good_slope {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ good g c) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    c*u ≤ g (x+u) - g x := mem_iInter₂.mp hx.2 u hu

lemma goodCompact (h : Weight w) (b : ℝ) : IsCompact (good (prim w) b) := by
  refine isCompact_Icc.inter_right (isClosed_iInter fun u => isClosed_iInter fun _ => ?_)
  exact isClosed_le continuous_const
    ((h.lip.continuous.comp (continuous_id.add continuous_const)).sub h.lip.continuous)

def rate (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

lemma rate_le (n : ℕ) : rate n ≤ 1 := by
  unfold rate
  exact div_le_self zero_le_one (by simp)

lemma mem_some_good {g : ℝ → ℝ} (hg : StrictMono g) {x v : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hv : 0 < v) (hd : HasDerivAt g v x) :
    x ∈ ⋃ n, good g (rate n) := by
  have H := (hasDerivAt_iff_tendsto_slope.mp hd).eventually
    (lt_mem_nhds (show v/2 < v by linarith))
  obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hgr := hg (show x < x+r by linarith)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (half_pos hv) (sub_pos.mpr hgr))
  refine mem_iUnion.mpr ⟨n, hx, mem_iInter₂.mpr ?_⟩
  intro u hu
  change rate n * u ≤ g (x+u) - g x
  rcases hu.1.eq_or_lt with h0|h0
  · simp [← h0]
  by_cases hur : u < r
  · have hmem : x+u ∈ s := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]
      exact hur)
    have hh : v/2 < slope g x (x+u) :=
      hsub ⟨hmem, show x+u ≠ x by linarith⟩
    rw [slope_def_field, add_sub_cancel_left] at hh
    exact ((lt_div_iff₀ h0).mp ((lt_min_iff.mp hn).1.trans hh)).le
  · have h1 : rate n < g (x+r) - g x := (lt_min_iff.mp hn).2
    exact (mul_le_of_le_one_right (rate_pos n).le hu.2).trans
      (h1.le.trans (sub_le_sub (hg.monotone (by linarith)) le_rfl))

theorem good_exists (h : Weight w) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < volume (good (prim w) c) := by
  have H : Icc (0:ℝ) 1 ≤ᵐ[volume] ⋃ n, good (prim w) (rate n) := by
    have hd := (h.int 0 1).ae_hasDerivAt_integral
    rw [uIcc_of_le zero_le_one] at hd
    filter_upwards [hd, h.pos] with x hx hp hx'
    exact mem_some_good h.mono hx' hp (hx hx' 0 (left_mem_Icc.mpr zero_le_one))
  have hp := lt_of_lt_of_le (by simp : 0 < volume (Icc (0:ℝ) 1)) (measure_mono_ae H)
  by_contra! hn
  exact hp.ne' (measure_iUnion_null_iff.mpr fun n =>
    nonpos_iff_eq_zero.mp (hn _ (rate_pos n) (rate_le n)))
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

variable {w : ℝ → ℝ} {c x u v : ℝ}

def inc (f : ℝ → ℝ) (u x : ℝ) := f (x+u) - f x

lemma Weight.inc_mono (h : Weight w) (hu : 0 ≤ u) : Monotone (inc (prim (prim w)) u) := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (((h.der (x+u)).comp_add_const x u).sub (h.der x)).differentiableAt
  · intro x
    have hd : HasDerivAt (inc (prim (prim w)) u) (prim w (x+u) - prim w x) x :=
      ((h.der (x+u)).comp_add_const x u).sub (h.der x)
    rw [hd.deriv]
    exact sub_nonneg.mpr (h.mono.monotone (by linarith))

lemma inc_lower_aux (h : Weight w) (hx : x ∈ good (prim w) c)
    (hc : 0 < c) (hc' : c ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) (hv : 0 < v) (hvu : v ≤ u) :
    c^2 / 4 * u * v ≤ inc (prim (prim w)) u (x+v) - inc (prim (prim w)) u x := by
  let F := inc (prim (prim w)) u
  let r := c*v/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ v := by unfold r; nlinarith
  have hd (z) : HasDerivAt F (prim w (z+u) - prim w z) z :=
    ((h.der (z+u)).comp_add_const z u).sub (h.der z)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F _ (show x < x+r by linarith)
    (continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt) |>.continuousOn)
    (fun z _ => hd z)
  rw [add_sub_cancel_left, eq_div_iff hr.ne'] at he
  have h1 := good_slope hx hu
  have h2 := h.mono.monotone (show x+u ≤ z+u by linarith [hz.1])
  have h3 := h.lip.dist_le_mul z x
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hz.1), abs_of_pos (sub_pos.mpr (h.mono hz.1))] at h3
  have h4 : c*u/2 ≤ prim w (z+u) - prim w z := by
    have := hz.2
    unfold r at this
    nlinarith
  calc
    _ = c*u/2*r := by unfold r; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hr.le
    _ = F (x+r) - F x := he
    _ ≤ _ := sub_le_sub (h.inc_mono hu.1 (by linarith)) le_rfl

lemma inc_lower (h : Weight w) (hx : x ∈ good (prim w) c)
    (hc : 0 < c) (hc' : c ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    c^2 / 4 * u * v ≤ inc (prim (prim w)) u (x+v) - inc (prim (prim w)) u x := by
  rcases hu.1.eq_or_lt with h0 | h0
  · simp [← h0, inc]
  rcases hv.1.eq_or_lt with h1 | h1
  · simp [← h1]
  rcases le_total v u with hle|hle
  · exact inc_lower_aux h hx hc hc' hu h1 hle
  have H := inc_lower_aux h hx hc hc' hv h0 hle
  unfold inc at *
  rw [show x+u+v=x+v+u by ring] at H
  linarith

lemma band_width (h : Weight w) (hc : 0 < c) (hc' : c ≤ 1)
    {y d δ D : ℝ} (hx : x ∈ good (prim w) c) (hy : y ∈ good (prim w) c)
    (hxy : x ≤ y) (hu : u ∈ Icc (0:ℝ) 1)
    (hx' : |inc (prim (prim w)) u x - d| ≤ δ)
    (hy' : |inc (prim (prim w)) u y - d| ≤ δ)
    (hD : D ≤ 2*u + δ) :
    D * (y-x) ≤ (16/c^2 + 1) * δ := by
  have hv : y-x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hxy, by linarith [hx.1.1, hy.1.2]⟩
  have H := inc_lower h hx hc hc' hu hv
  rw [add_sub_cancel] at H
  have hδ := (abs_nonneg _).trans hx'
  have H' : 2*u*(y-x) ≤ 16/c^2 * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [(abs_le.mp hx').1, (abs_le.mp hy').2]
  nlinarith [hv.1, hv.2]
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

def slab (f : ℝ → ℝ) (p : Plane) (s : Set ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 - p 0 ∈ s ∧ z.2 - p 1 - f (z.1 - p 0) ∈ Icc 0 δ}

def strip (f : ℝ → ℝ) (p : Plane) (s : Set ℝ) (δ : ℝ) : Set Plane :=
  axes ⁻¹' slab f p s δ

variable {f : ℝ → ℝ} {s : Set ℝ} {p q z : Plane} {δ : ℝ}

lemma slab_meas (hf : Continuous f) (p : Plane) (hs : MeasurableSet s) (δ : ℝ) :
    MeasurableSet (slab f p s δ) := by
  have hc := continuous_fst (X := ℝ) (Y := ℝ) |>.sub (continuous_const (y := p 0))
  exact (hs.preimage hc.measurable).inter (measurableSet_Icc.preimage
    ((continuous_snd.sub continuous_const).sub (hf.comp hc)).measurable)

lemma strip_meas (hf : Continuous f) (p : Plane) (hs : MeasurableSet s) (δ : ℝ) :
    MeasurableSet (strip f p s δ) :=
  (slab_meas hf p hs δ).preimage axes_volume.measurable

lemma strip_area (hf : Continuous f) (p : Plane) (hs : MeasurableSet s) (δ : ℝ) :
    volume (strip f p s δ) = ENNReal.ofReal δ * volume s := by
  classical
  have h := slab_meas hf p hs δ
  rw [strip, axes_volume.measure_preimage h.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply h]
  let t := (fun x : ℝ => x - p 0) ⁻¹' s
  have ht := (measurePreserving_sub_right volume (p 0)).measurable hs
  have H (x : ℝ) : volume (Prod.mk x ⁻¹' slab f p s δ) =
      t.indicator (fun _ => ENNReal.ofReal δ) x := by
    by_cases hx : x-p 0 ∈ s
    · rw [indicator_of_mem (show x ∈ t from hx)]
      have he : Prod.mk x ⁻¹' slab f p s δ =
          (fun y : ℝ => y - (p 1 + f (x-p 0))) ⁻¹' Icc 0 δ := by
        ext y
        simp [slab, hx, sub_add_eq_sub_sub]
      rw [he, (measurePreserving_sub_right volume _).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem (show x ∉ t from hx)]
      have he : Prod.mk x ⁻¹' slab f p s δ = ∅ := by ext y; simp [slab, hx]
      rw [he, measure_empty]
  simp_rw [H]
  rw [lintegral_indicator ht, lintegral_const, Measure.restrict_apply_univ,
    (measurePreserving_sub_right volume (p 0)).measure_preimage hs.nullMeasurableSet]

lemma strip_real (hf : Continuous f) (p : Plane) (hs : MeasurableSet s) (hδ : 0 < δ) :
    volume.real (strip f p s δ) = δ * volume.real s := by
  rw [Measure.real_def, strip_area hf p hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
    Measure.real_def]

lemma strip_support {E : Set Plane} (hp : p ∈ E) (hs : s ⊆ Icc 0 1)
    (hz : z ∈ strip f p s δ) :
    z ∈ (E + graphOver f (Icc 0 1)) + vert '' Icc 0 δ := by
  let x := z 0 - p 0
  let y := z 1 - p 1 - f x
  have H : x ∈ s ∧ y ∈ Icc 0 δ := hz
  refine ⟨_, ⟨p,hp,pt f x,⟨x,hs H.1,rfl⟩,rfl⟩, vert y,⟨y,H.2,rfl⟩, ?_⟩
  ext i
  fin_cases i
  · change p 0 + (z 0 - p 0) + 0 = z 0
    ring
  · change p 1 + f x + (z 1 - p 1 - f x) = z 1
    ring

lemma plane_dist (p q : Plane) : dist p q ≤ |q 0 - p 0| + |q 1 - p 1| := by
  rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [mul_nonneg (abs_nonneg (q 0 - p 0)) (abs_nonneg (q 1 - p 1))]⟩

lemma both_strips (hf : LipschitzOnWith 1 f (Icc 0 1)) (hs : s ⊆ Icc 0 1)
    (hpq : p 0 ≤ q 0) (hz : z ∈ strip f p s δ ∩ strip f q s δ) :
    z 0 - q 0 ∈ s ∧ q 0 - p 0 ∈ Icc (0:ℝ) 1 ∧
      |inc f (q 0 - p 0) (z 0 - q 0) - (q 1 - p 1)| ≤ δ ∧
      dist p q ≤ 2*(q 0 - p 0) + δ := by
  have H (a : Plane) (ha : z ∈ strip f a s δ) :
      z 0 - a 0 ∈ s ∧ z 1 - a 1 - f (z 0 - a 0) ∈ Icc 0 δ := ha
  obtain ⟨hp, hp₁, hp₂⟩ := H p hz.1
  obtain ⟨hq, hq₁, hq₂⟩ := H q hz.2
  refine ⟨hq, ⟨sub_nonneg.mpr hpq, by linarith [(hs hp).2, (hs hq).1]⟩, ?_, ?_⟩
  · unfold inc
    rw [show z 0 - q 0 + (q 0 - p 0) = z 0 - p 0 by ring, abs_le]
    constructor <;> linarith
  · have hl := hf.dist_le_mul _ (hs hp) _ (hs hq)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonneg (by linarith : 0 ≤ z 0 - p 0 - (z 0 - q 0)), abs_le] at hl
    apply (plane_dist p q).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hpq), ← le_sub_iff_add_le', abs_le]
    constructor <;> linarith
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

variable {w : ℝ → ℝ} {c δ : ℝ}

def tube (w : ℝ → ℝ) (c δ : ℝ) (p : Plane) : Set Plane :=
  strip (prim (prim w)) p (good (prim w) c) δ

lemma tube_area (h : Weight w) (c : ℝ) (hδ : 0 < δ) (p : Plane) :
    volume.real (tube w c δ p) = δ * volume.real (good (prim w) c) :=
  strip_real h.cont p (goodCompact h c).measurableSet hδ

lemma tube_fin (h : Weight w) (c δ : ℝ) (p : Plane) : volume (tube w c δ p) ≠ ∞ := by
  rw [tube, strip_area h.cont p (goodCompact h c).measurableSet]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (goodCompact h c).measure_lt_top.ne

lemma separation (h : Weight w) (hc : 0 < c) (hc' : c ≤ 1) {p q : Plane} (hpq : p 0 ≤ q 0)
    {z z' : Plane} (hz : z ∈ tube w c δ p ∩ tube w c δ q)
    (hz' : z' ∈ tube w c δ p ∩ tube w c δ q) (hle : z 0 ≤ z' 0) :
    dist p q * ((z' 0-q 0) - (z 0-q 0)) ≤ (16/c^2 + 1) * δ := by
  have hs : good (prim w) c ⊆ Icc 0 1 := inter_subset_left
  obtain ⟨hx, hu, hx', hd⟩ := both_strips h.graphLip hs hpq hz
  obtain ⟨hy, _, hy', _⟩ := both_strips h.graphLip hs hpq hz'
  exact band_width h hc hc' hx hy (by linarith) hu hx' hy' hd

lemma overlap_ordered (h : Weight w) (hc : 0 < c) (hc' : c ≤ 1) (hδ : 0 < δ)
    {p q : Plane} (hpq : p 0 ≤ q 0) :
    dist p q * volume.real (tube w c δ p ∩ tube w c δ q) ≤ 2*(16/c^2+1)*δ^2 := by
  by_cases he : p = q
  · subst q
    rw [dist_self, zero_mul]
    positivity
  have hd := dist_pos.mpr he
  rcases (tube w c δ p ∩ tube w c δ q).eq_empty_or_nonempty with hs|⟨z,hz⟩
  · rw [hs, measureReal_empty, mul_zero]
    positivity
  let L := (16/c^2+1)*δ/dist p q
  let x := z 0 - q 0
  let J := Icc (x-L) (x+L)
  have hL : 0 < L := by unfold L; positivity
  have hsub : tube w c δ p ∩ tube w c δ q ⊆ strip (prim (prim w)) q J δ := by
    intro y hy
    refine ⟨?_, hy.2.2⟩
    change y 0 - q 0 ∈ Icc (x-L) (x+L)
    rcases le_total (z 0) (y 0) with hle|hle
    · have H : y 0 - q 0 - x ≤ L := (le_div_iff₀' hd).mpr
        (separation h hc hc' hpq hz hy hle)
      unfold x at *
      constructor <;> linarith
    · have H : x - (y 0 - q 0) ≤ L := (le_div_iff₀' hd).mpr
        (separation h hc hc' hpq hy hz hle)
      unfold x at *
      constructor <;> linarith
  have hfin : volume (strip (prim (prim w)) q J δ) ≠ ∞ := by
    rw [strip_area h.cont _ measurableSet_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_lt_top.ne
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hd.le)
  rw [strip_real h.cont _ measurableSet_Icc hδ, show volume.real J = x+L-(x-L) from
    Real.volume_real_Icc_of_le (by linarith)]
  unfold L
  apply le_of_eq
  field_simp
  ring

lemma overlap (h : Weight w) (hc : 0 < c) (hc' : c ≤ 1) (hδ : 0 < δ) (p q : Plane) :
    dist p q * volume.real (tube w c δ p ∩ tube w c δ q) ≤ 2*(16/c^2+1)*δ^2 := by
  rcases le_total (p 0) (q 0) with hp|hp
  · exact overlap_ordered h hc hc' hδ hp
  · rw [inter_comm, dist_comm]
    exact overlap_ordered h hc hc' hδ hp
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

variable {E : Set Plane} {s : ℝ≥0}

lemma cover_floor (h : (s : ℝ≥0∞) < dimH E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (ι : Type) [Fintype ι] (p : ι → Plane) (r : ι → ℝ),
      (∀ i, 0 < r i) → (∀ i, r i ≤ ρ) → E ⊆ ⋃ i, ball (p i) (4*r i) →
      1 < ∑ i, (8*r i)^(s:ℝ) := by
  classical
  by_contra! H
  choose ι inst p r hr hr' hsub hcost using fun n => H (rate n) (rate_pos n)
  let B := fun n (i : ι n) => ball (p n i) (4*r n i)
  have he (n) (i : ι n) : ediam (B n i) ≤ ENNReal.ofReal (8*r n i) := by
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    have h1 := mem_ball.mp hx
    have h2 := mem_ball.mp hy
    linarith [dist_triangle_right x y (p n i)]
  have ht : Tendsto (fun n => ENNReal.ofReal (8*rate n)) atTop (𝓝 0) := by
    have h0 : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.tendsto_ofReal (h0.const_mul 8)
  have hle := Measure.hausdorffMeasure_le_liminf_sum (ι := ι) (s:ℝ) E _ ht B
    (Eventually.of_forall fun n i => (he n i).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr' n i) (by norm_num))))
    (Eventually.of_forall hsub)
  rw [hausdorffMeasure_of_lt_dimH h] at hle
  apply not_le_of_gt (by simp : (1:ℝ≥0∞) < ∞)
  apply hle.trans
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ?_
  have Hn := ENNReal.ofReal_le_ofReal (hcost n)
  rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Real.rpow_nonneg (by have := hr n i; positivity) _)] at Hn
  apply le_trans _ Hn
  refine Finset.sum_le_sum fun i _ => ?_
  have := hr n i
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) s.coe_nonneg]
  exact ENNReal.rpow_le_rpow (he n i) s.coe_nonneg

def hits {n : ℕ} (p : Fin n → Plane) (x : Plane) (r : ℝ) : ℝ :=
  ∑ i, if dist (p i) x < r then (1:ℝ) else 0

lemma hits_disjoint {ι : Type} [Fintype ι] (q : ι → Plane) (r : ι → ℝ)
    (hd : Pairwise (fun i j => Disjoint (ball (q i) (r i)) (ball (q j) (r j))))
    {n : ℕ} (p : Fin n → Plane) : (∑ i, hits p (q i) (r i)) ≤ n := by
  classical
  unfold hits
  rw [Finset.sum_comm]
  have h1 (j : Fin n) :
      (∑ i, if dist (p j) (q i) < r i then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ i, dist (p j) (q i) < r i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), if_pos hi]
      intro k _ hk
      exact if_neg fun H => Set.disjoint_left.mp (hd hk) (mem_ball.mpr H) (mem_ball.mpr hi)
    · push Not at h
      simp [fun i => not_lt.mpr (h i)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h1 j)

theorem sparse_center (hE : IsCompact E) (h : (s : ℝ≥0∞) < dimH E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) (p : Fin n → Plane), ∃ x ∈ E,
      ∀ r : ℝ, 0 < r → r ≤ ρ → hits p x r ≤ ((n:ℝ)+1) * (8*r)^(s:ℝ) := by
  classical
  obtain ⟨ρ, hp, hcov⟩ := cover_floor h
  refine ⟨ρ, hp, ?_⟩
  intro n p
  by_contra! hn
  choose r hr hr' hc using fun x : E => hn x x.property
  obtain ⟨u, _, hdis, hsub⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    univ (fun x : E => (x:Plane)) r ρ (fun i _ => hr' i) 4 (by norm_num)
  let B := fun i : u => ball (i.val : Plane) (4*r i.val)
  have hcover : E ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨y, hy, hy'⟩ := hsub ⟨x,hx⟩ trivial
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, hy' (mem_ball_self (hr _))⟩
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover B (fun _ => isOpen_ball) hcover
  let q := fun i : t => (i.val.val : Plane)
  let l := fun i : t => r i.val.val
  have H := hcov t q l (fun i => hr _) (fun i => hr' _) (by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, hi'⟩)
  have hd : Pairwise (fun i j => Disjoint (ball (q i) (l i)) (ball (q j) (l j))) := by
    intro i j hij
    exact hdis i.val.property j.val.property (fun he => hij (Subtype.ext (Subtype.ext he)))
  have H' := mul_lt_mul_of_pos_left H (show 0 < (n:ℝ)+1 by positivity)
  rw [mul_one, Finset.mul_sum] at H'
  have hh := H'.trans_le ((Finset.sum_le_sum (fun i _ => (hc i.val.val).le)).trans
    (hits_disjoint q l hd p))
  linarith
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

variable {n : ℕ} {p : Fin n → Plane} {x : Plane} {s B ρ : ℝ}

lemma tail_step (hB : 0 < B) (a : Fin n → ℝ)
    (ha : ∀ i, dist (p i) x * a i ≤ B) {r : ℝ} (hr : 0 < r) :
    (∑ i, max (a i - B/r) 0) ≤
      (∑ i, max (a i - B/(r/2)) 0) + hits p x r * (B/r) := by
  unfold hits
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rw [one_mul, show B/(r/2) = 2*(B/r) by ring]
    exact max_le (by linarith [le_max_left (a i - 2*(B/r)) 0])
      (by positivity)
  · rename_i h
    rw [zero_mul, add_zero]
    have hle : a i ≤ B/r := by
      rw [le_div_iff₀ hr]
      by_cases hi : 0 ≤ a i
      · nlinarith [ha i, le_of_not_gt h]
      · nlinarith
    exact (max_le (sub_nonpos.mpr hle) le_rfl).trans (le_max_right _ _)

lemma tail_sum (hB : 0 < B)
    (sp : ∀ r, 0 < r → r ≤ ρ → hits p x r ≤ ((n:ℝ)+1) * (8*r)^s)
    (a : Fin n → ℝ) (ha : ∀ i, dist (p i) x * a i ≤ B)
    (D : ℝ) (hD : 0 < D) (he : D / 2^(s-1) + 8^s * B = D)
    (k : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ ρ)
    (hk : ∀ i, a i ≤ B/(r/2^k)) :
    (∑ i, max (a i - B/r) 0) ≤ ((n:ℝ)+1) * D * r^(s-1) := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero, div_one] at hk
    exact (Finset.sum_nonpos fun i _ => max_le (sub_nonpos.mpr (hk i)) le_rfl).trans
      (by positivity)
  | succ k ih =>
    have h' := ih (half_pos hr) (by linarith : r/2 ≤ ρ)
      (fun i => by rw [show r/2 / 2^k = r/2^(k+1) by ring]; exact hk i)
    refine (tail_step hB a ha hr).trans ((add_le_add h'
      (mul_le_mul_of_nonneg_right (sp r hr hr') (by positivity : 0 ≤ B/r))).trans ?_)
    rw [Real.div_rpow hr.le (by norm_num), Real.mul_rpow (by norm_num) hr.le,
      Real.rpow_sub_one hr.ne']
    apply le_of_eq
    linear_combination ((n:ℝ)+1) * r^s / r * he

lemma row_estimate (hs : 1 < s) (hB : 0 < B) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Plane) (x : Plane),
      (∀ r, 0 < r → r ≤ ρ → hits p x r ≤ ((n:ℝ)+1) * (8*r)^s) →
      ∀ a : Fin n → ℝ, (∀ i, dist (p i) x * a i ≤ B) →
        ∑ i, a i ≤ ((n:ℝ)+1) * C := by
  have h2 := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) (sub_pos.mpr hs)
  let D := 8^s * B / (1 - 1 / 2^(s-1))
  have hden : 0 < (1:ℝ) - 1 / 2^(s-1) := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hD : 0 < D := by unfold D; positivity
  have he : D / 2^(s-1) + 8^s * B = D := by
    have hd : D * (1 - 1/2^(s-1)) = 8^s * B := div_mul_cancel₀ _ hden.ne'
    rw [← hd]
    ring
  refine ⟨D*ρ^(s-1) + B/ρ, by positivity, ?_⟩
  intro n p x sp a ha
  obtain ⟨k, hk⟩ := (eventually_all.mpr fun i : Fin n =>
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop
      (a i * ρ / B)).exists
  have hk' (i) : a i ≤ B/(ρ/2^k) := by
    rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hB).mp (hk i)]
  have H := tail_sum hB sp a ha D hD he k hρ le_rfl hk'
  have H' := (Finset.sum_le_sum (s := Finset.univ)
    (fun i => fun _ => le_max_left (a i - B/ρ) 0)).trans H
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at H'
  linarith [show 0 < B/ρ by positivity]
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

theorem choose_cloud {E : Set Plane} (hE : IsCompact E) (hd : 1 < dimH E)
    {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Plane → Plane → ℝ) (M : ℝ),
      (∀ x y, A x y = A y x) →
      (∀ x y, dist x y * A x y ≤ B) → (∀ x, A x x ≤ M) →
      ∀ n : ℕ, ∃ p : Fin n → Plane, (∀ i, p i ∈ E) ∧
        (∑ i, ∑ j, A (p i) (p j)) ≤ n*M + C*(n:ℝ)^2 := by
  obtain ⟨s, hs, h⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  have hs' : 1 < (s:ℝ) := by exact_mod_cast hs
  obtain ⟨ρ, hp, hsp⟩ := sparse_center hE h
  obtain ⟨C, hc, hrow⟩ := row_estimate hs' hB hp
  refine ⟨2*C, by positivity, ?_⟩
  intro A M hsym ha hdiag n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨p, hpe, hsum⟩ := ih
    obtain ⟨x, hx, hcount⟩ := hsp n p
    have H := hrow n p x hcount (fun i => A (p i) x) (fun i => ha _ _)
    refine ⟨Fin.cons x p, ?_, ?_⟩
    · intro i
      exact Fin.cases (by simpa using hx) (fun j => by simpa using hpe j) i
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
        Nat.cast_succ]
      have he : (∑ i, A x (p i)) = ∑ i, A (p i) x :=
        Finset.sum_congr rfl fun i _ => hsym _ _
      nlinarith [hdiag x]
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

lemma moment_bound {n : ℕ} (A : Fin n → Set Plane) (U : Set Plane)
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, A i ⊆ U) (hu : IsCompact U) (a : ℝ) :
    2*a*(∑ i, volume.real (A i)) ≤
      (∑ i, ∑ j, volume.real (A i ∩ A j)) + a^2*volume.real U := by
  classical
  let g := fun (s : Set Plane) => s.indicator (1 : Plane → ℝ)
  let F := fun x => ∑ i, g (A i) x
  let G := fun x => ∑ i, ∑ j, g (A i ∩ A j) x
  have hg (s : Set Plane) (h : MeasurableSet s) (ht : s ⊆ U) : Integrable (g s) volume :=
    (integrable_indicator_iff h).mpr (integrableOn_const (measure_mono ht |>.trans_lt
      (hu.measure_lt_top (μ := volume))).ne)
  have h1 (i) := hg (A i) (hm i) (hs i)
  have h2 (i j) := hg (A i ∩ A j) ((hm i).inter (hm j)) (inter_subset_left.trans (hs i))
  have h3 (i) : Integrable (fun x => ∑ j, g (A i ∩ A j) x) volume :=
    integrable_finsetSum _ fun j _ => h2 i j
  have hF : Integrable F volume := integrable_finsetSum _ fun i _ => h1 i
  have hG : Integrable G volume := integrable_finsetSum _ fun i _ => h3 i
  have hU := hg U hu.measurableSet (Subset.refl _)
  have he (x : Plane) : G x = (F x)^2 := by
    unfold G F
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [g, hi, hj]
  have hp (x : Plane) : 2*a*F x ≤ G x + a^2*g U x := by
    rw [he]
    by_cases hx : x ∈ U
    · have hux : g U x = 1 := indicator_of_mem hx _
      rw [hux]
      nlinarith [sq_nonneg (a - F x)]
    · have hfx : F x = 0 := Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun h => hx (hs i h)) _
      rw [hfx, show g U x = 0 from indicator_of_notMem hx _]
      simp
  have H := integral_mono (hF.const_mul (2*a)) (hG.add (hU.const_mul (a^2))) hp
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hG (hU.const_mul _), integral_const_mul,
    show (∫ x, g U x) = volume.real U from integral_indicator_one hu.measurableSet] at H
  unfold F G at H
  rw [integral_finsetSum _ (fun i _ => h1 i), integral_finsetSum _ (fun i _ => h3 i)] at H
  have hf (i) : (∫ x, g (A i) x) = volume.real (A i) := integral_indicator_one (hm i)
  have hg' (i) : (∫ x, ∑ j, g (A i ∩ A j) x) = ∑ j, volume.real (A i ∩ A j) := by
    rw [integral_finsetSum _ (fun j _ => h2 i j)]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((hm i).inter (hm j))
  simp_rw [hf, hg'] at H
  exact H

lemma area_floor {n : ℕ} (A : Fin n → Set Plane) (U : Set Plane)
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, A i ⊆ U) (hu : IsCompact U)
    {m C δ : ℝ} (hp : 0 < m) (hc : 0 < C) (hd : 0 < δ) (hn : 0 < (n:ℝ))
    (h1 : ∀ i, volume.real (A i) = δ*m)
    (h2 : (∑ i, ∑ j, volume.real (A i ∩ A j)) ≤ C*((n:ℝ)*δ)^2) :
    m^2/C ≤ volume.real U := by
  have H := moment_bound A U hm hs hu ((n:ℝ)*δ*C/m)
  simp_rw [h1] at H
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  apply (div_le_iff₀ hc).mpr
  have h := H.trans (add_le_add_left h2 _)
  field_simp at h
  nlinarith
end Curve
end

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate
open OMA.S_arxiv_2608_28770

noncomputable section
namespace Curve

theorem positive_of_tubes {S : Set Plane} (h : IsCompact S) {b : ℝ} (hb : 0 < b)
    (H : ∀ δ : ℝ, 0 < δ → b ≤ volume.real (S + vert '' Icc 0 δ)) :
    0 < volume S := by
  by_contra! h0
  obtain ⟨U, hU, ho, hlt⟩ := S.exists_isOpen_lt_of_lt _ (lt_of_le_of_lt h0
    (ENNReal.ofReal_pos.mpr hb))
  obtain ⟨δ, hδ, hsub⟩ := h.exists_cthickening_subset_open ho hU
  have hs : S + vert '' Icc 0 δ ⊆ U := by
    rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    refine hsub (mem_cthickening_of_dist_le _ x _ _ hx ?_)
    change dist (x + vert y) x ≤ δ
    rw [add_comm x, dist_add_self_left, ← dist_zero_right]
    apply (plane_dist _ _).trans
    change |(0:ℝ)-0| + |(0:ℝ)-y| ≤ δ
    rw [sub_self, abs_zero, zero_add, zero_sub, abs_neg, abs_of_nonneg hy.1]
    exact hy.2
  exact hlt.not_ge ((ENNReal.ofReal_le_ofReal (H δ hδ)).trans
    (ENNReal.ofReal_toReal_le.trans (measure_mono hs)))

theorem positive_sum {w : ℝ → ℝ} (h : Weight w) {E : Set Plane} (hE : IsCompact E)
    (hd : 1 < dimH E) : 0 < volume (E + graphOver (prim (prim w)) (Icc 0 1)) := by
  obtain ⟨c, hc, hc', hpos⟩ := good_exists h
  let K := good (prim w) c
  let m := volume.real K
  have hk : IsCompact K := goodCompact h c
  have hm : 0 < m := ENNReal.toReal_pos hpos.ne' hk.measure_lt_top.ne
  let B := 2*(16/c^2+1)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C, hC, hchoose⟩ := choose_cloud hE hd hB
  have hs := hE.add (graphCompact h.graphLip)
  apply positive_of_tubes hs (show 0 < m^2/(1+C) by positivity)
  intro δ hδ
  let A := fun p q => volume.real (tube w c δ p ∩ tube w c δ q) / δ^2
  have hsym (x y) : A x y = A y x := by unfold A; rw [inter_comm]
  have ha (x y) : dist x y * A x y ≤ B := by
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact overlap h hc hc' hδ x y
  have hdiag (x) : A x x ≤ m / δ := by
    unfold A
    rw [inter_self, tube_area h c hδ]
    change δ*m/δ^2 ≤ m/δ
    field_simp
    exact le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (m/δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  obtain ⟨p, hpe, hsum⟩ := hchoose A _ hsym ha hdiag n
  have ht (i) : MeasurableSet (tube w c δ (p i)) := strip_meas h.cont _ hk.measurableSet _
  have hsub (i) : tube w c δ (p i) ⊆
      (E + graphOver (prim (prim w)) (Icc 0 1)) + vert '' Icc 0 δ :=
    fun _ hz => strip_support (hpe i) inter_subset_left hz
  refine area_floor (fun i => tube w c δ (p i)) _ ht hsub
    (hs.add (isCompact_Icc.image vert_cont)) hm (by positivity) hδ hn'
    (fun i => tube_area h c hδ _) ?_
  unfold A at hsum
  simp_rw [← Finset.sum_div] at hsum
  rw [div_le_iff₀ (by positivity)] at hsum
  apply hsum.trans
  have h1 := mul_le_mul_of_nonneg_left hn.le hn'.le
  calc
    _ ≤ ((n:ℝ)*n + C*(n:ℝ)^2)*δ^2 := by gcongr
    _ = _ := by ring

theorem threshold {w : ℝ → ℝ} (h : Weight w) :
    T (graphOver (prim (prim w)) (Icc 0 1)) = 1 := by
  apply le_antisymm _ (one_le_T h.cont _)
  exact sInf_le (show (1:ℝ≥0∞) ∈ {t : ℝ≥0∞ | ∀ E : Set Plane, IsCompact E →
    t < dimH E → 0 < volume (E + graphOver (prim (prim w)) (Icc 0 1))} from
      fun _ he hd => positive_sum h he hd)
end Curve
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28770.main := by
  obtain ⟨w, hw, h⟩ := Curve.exists_curve
  exact ⟨0, 1, Curve.prim (Curve.prim w), zero_lt_one, hw.conv,
    ⟨1, hw.graphLip⟩, Curve.threshold hw, h⟩
