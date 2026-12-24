import OMAStatements.S_mo_186349
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Interval

namespace Capacity

private theorem density (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) (s : ℝ) (hs : 0 < s)
    (H : ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ μ : Measure X, μ univ < ENNReal.ofReal ε ∧
          ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ r < δ ∧
            ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r)) :
    μH[s] E = 0 := by
  classical
  obtain ⟨c, hc, h⟩ := H
  let K := (8 : ℝ) ^ s / c
  have hK : 0 < K := by unfold K; positivity
  have cover (δ : ℝ) (hδ : 0 < δ) :
      ∃ (u : Set E) (_ : u.Countable) (t : u → Set X),
        (∀ i, ediam (t i) ≤ ENNReal.ofReal (8 * δ)) ∧
        E ⊆ ⋃ i, t i ∧
        ∑' i, ediam (t i) ^ s ≤ ENNReal.ofReal (K * δ) := by
    obtain ⟨μ, hm, hb⟩ := h δ hδ δ hδ
    choose r hr hd he using fun x : E => hb x x.property
    obtain ⟨u, -, hu, hv⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        univ (fun x : E => (x : X)) r δ (fun x _ => (hd x).le) 4 (by norm_num)
    have hu' := hu.countable_of_nonempty_interior fun x _ =>
      ⟨(x : X), mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (hr x))⟩
    let := hu'.to_subtype
    let t (i : u) := closedBall (i.val.val) (4 * r i)
    let b (i : u) := closedBall (i.val.val) (r i)
    have ht (i : u) : ediam (t i) ≤ ENNReal.ofReal (8 * r i) := by
      apply ediam_le_of_forall_dist_le
      intro x hx y hy
      have hx' := mem_closedBall.mp hx
      have hy' := mem_closedBall.mp hy
      linarith [dist_triangle_right x y i.val.val]
    refine ⟨u, hu', t, fun i => (ht i).trans (ENNReal.ofReal_le_ofReal (by
      gcongr; exact (hd i).le)), ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hv ⟨x, hx⟩ (mem_univ _)
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy (mem_closedBall_self (hr ⟨x, hx⟩).le)⟩
    · have hdis : Pairwise (Function.onFun Disjoint b) :=
        fun i j hij => hu i.property j.property (fun e => hij (Subtype.ext e))
      calc
        _ ≤ ∑' i : u, ENNReal.ofReal K * μ (b i) := by
          apply ENNReal.tsum_le_tsum
          intro i
          have hp := hr i
          refine (ENNReal.rpow_le_rpow (ht i) hs.le).trans ?_
          refine le_trans ?_ (mul_le_mul_right (he i) (ENNReal.ofReal K))
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
            ← ENNReal.ofReal_mul hK.le, Real.mul_rpow (by norm_num) hp.le]
          apply ENNReal.ofReal_le_ofReal
          unfold K
          exact le_of_eq (by field_simp)
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis (fun _ => measurableSet_closedBall),
            ENNReal.ofReal_mul hK.le]
          exact mul_le_mul_right ((measure_mono (subset_univ _)).trans hm.le) _
  let f (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hf : Tendsto f atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu t ht he hm using fun n => cover (f n) (by unfold f; positivity)
  let : ∀ n, Countable (u n) := fun n => (hu n).to_subtype
  have lim (a : ℝ) : Tendsto (fun n => ENNReal.ofReal (a * f n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hf.const_mul a)
  apply le_zero_iff.mp
  refine (Measure.hausdorffMeasure_le_liminf_tsum s E _ (lim 8) t
    (Eventually.of_forall ht) (Eventually.of_forall he)).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall hm)).trans (lim K).liminf_eq.le

end Capacity

theorem OMA.solution : type_of% @OMA.S_mo_186349.main := by
  refine ⟨⟨Capacity.density, ?_⟩, ?_, ?_⟩
  · intro X _ _ _ _ E d h
    apply dimH_le
    intro s hs
    by_cases hd : d < s
    · have hp : 0 < (s : ℝ) := by exact_mod_cast (lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ d) hd)
      exact False.elim (ENNReal.zero_ne_top ((Capacity.density X E s hp (h s hd)).symm.trans hs))
    · exact_mod_cast le_of_not_gt hd
  · intro n q s C r hq hs hC hr hsmall E hE hsum hl
    by_contra! h
    let a := (s - (n - q)) / q
    have ha : 0 < a := div_pos (sub_pos.mpr hs) hq
    have hz : (2 : ℝ) ^ (-a) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hg := (hasSum_geometric_of_lt_one (by positivity) hz).mul_left
      (C ^ (1 / q) * r ^ a)
    have bound (k : ℕ) :
        (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) ≤
          C ^ (1 / q) * r ^ a * ((2 : ℝ) ^ (-a)) ^ k := by
      let x := (2 : ℝ) ^ (-(k : ℤ)) * r
      have hx : 0 < x := by unfold x; positivity
      calc
        _ ≤ (C * x ^ s / x ^ (n - q)) ^ (1 / q) :=
          Real.rpow_le_rpow (div_nonneg (hE k) (Real.rpow_nonneg hx.le _))
            (div_le_div_of_nonneg_right (h k) (Real.rpow_nonneg hx.le _)) (by positivity)
        _ = C ^ (1 / q) * x ^ a := by
          rw [mul_div_assoc, ← Real.rpow_sub hx, Real.mul_rpow hC.le (by positivity),
            ← Real.rpow_mul hx.le, ← div_eq_mul_one_div]
        _ = _ := by
          unfold x
          rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_intCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast
          rw [show -(k : ℝ) * a = -a * k by ring]
          ring
    have hh := hl.trans ((hsum.tsum_le_tsum bound hg.summable).trans hg.tsum_eq.le)
    rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr hz)] at hh
    change r ^ a < (1 - (2 : ℝ) ^ (-a)) / (2 * C ^ (1 / q)) at hsmall
    rw [lt_div_iff₀ (by positivity)] at hsmall
    linarith
  · intro n q r R hq hn hr hR α D u
    have hα : 0 < α := div_pos (sub_pos.mpr hn) (sub_pos.mpr hq)
    have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr hR (neg_neg_of_pos hα))
    have hi : (∫ t in r..R, t ^ (-α - 1)) = D / α := by
      rw [integral_rpow (Or.inr ⟨by linarith, by
        rw [uIcc_of_le hR.le]
        exact fun h => hr.not_ge h.1⟩), sub_add_cancel]
      unfold D
      ring
    have he : α * (q - 1) = n - q := div_mul_cancel₀ _ (by linarith)
    refine ⟨hD, ?_, ?_, ?_⟩
    · have hu : u = fun t => (-α / D) * t ^ (-α - 1) := by
        funext t
        unfold u
        ring
      rw [hu, intervalIntegral.integral_const_mul, hi]
      field_simp
    · calc
        _ = ∫ t in r..R, (α / D) ^ q * t ^ (-α - 1) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hR.le] at ht
          have hp := hr.trans_le ht.1
          dsimp [u]
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < α * t ^ (-α - 1)),
            abs_of_pos hD, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hp.le, mul_assoc, ← Real.rpow_add hp]
          rw [show (-α - 1) * q + (n - 1) = -α - 1 by linarith]
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, hi, Real.div_rpow hα.le hD.le,
            Real.rpow_neg hD.le, Real.rpow_sub hα, Real.rpow_sub hD, Real.rpow_one,
            Real.rpow_one]
          field_simp
    · apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [← he, show α * (q - 1) = -α * (-(q - 1)) by ring, Real.rpow_mul hr.le]
      apply Real.rpow_lt_rpow_of_neg hD _ (by linarith)
      exact sub_lt_self _ (Real.rpow_pos_of_pos (hr.trans hR) _)
