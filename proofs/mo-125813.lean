import OMAStatements.S_mo_125813
import Mathlib

namespace OMA.W95C
open MeasureTheory Set Filter Topology

noncomputable def φ (α s : ℝ) : ℝ := s ^ (-α-1) * Real.sin s ^ 2
noncomputable def D (α t : ℝ) : ℝ := if t ≤ 1 then t ^ (1-α) else t ^ (-α-1)

lemma phi_le (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (t s : ℝ) (ht : 0 < t) (hts : t ≤ s) :
    0 ≤ φ α s ∧ φ α s ≤ D α t := by
  have hs : 0 < s := ht.trans_le hts
  refine ⟨by unfold φ; positivity, ?_⟩
  unfold φ D
  have hsin2 : Real.sin s ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.cos s)]
  have hsin2' : Real.sin s ^ 2 ≤ s ^ 2 := by
    have := Real.abs_sin_le_abs (x := s)
    nlinarith [abs_nonneg (Real.sin s), sq_abs (Real.sin s), sq_abs s]
  have hp : 0 ≤ s ^ (-α-1) := by positivity
  split_ifs with h
  · calc s ^ (-α-1) * Real.sin s ^ 2 ≤ s ^ (-α-1) * s ^ 2 := by gcongr
      _ = s ^ (1-α) := by
        rw [show (1-α) = (-α-1) + 2 by ring, Real.rpow_add hs]; norm_cast
      _ ≤ t ^ (1-α) := Real.rpow_le_rpow_of_nonpos ht hts (by linarith)
  · calc s ^ (-α-1) * Real.sin s ^ 2 ≤ s ^ (-α-1) * 1 := by gcongr
      _ ≤ t ^ (-α-1) := by rw [mul_one]; exact Real.rpow_le_rpow_of_nonpos ht hts (by linarith)

lemma D_int (α : ℝ) (h1 : 1 < α) (h2 : α < 2) : IntegrableOn (D α) (Ioi 0) := by
  have e : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [e]
  refine IntegrableOn.union ?_ ?_
  · have : IntegrableOn (fun t : ℝ => t ^ (1-α)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1-α) (show (-1:ℝ) < 1-α by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp [D, ht.2]
  · refine (integrableOn_Ioi_rpow_of_lt (show -α-1 < -1 by linarith) zero_lt_one).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    simp [D, not_le.mpr (mem_Ioi.mp ht)]

lemma phi_meas (α x : ℝ) : Measurable (fun t : ℝ => φ α (x * ⌈t / x⌉₊)) := by
  unfold φ
  have h0 : Measurable (fun t : ℝ => ⌈t / x⌉₊) := Nat.measurable_ceil.comp (measurable_id.div_const x)
  have hc : Measurable (fun t : ℝ => x * (⌈t / x⌉₊ : ℝ)) :=
    measurable_const.mul (measurable_from_nat.comp h0)
  exact (hc.pow_const _).mul ((Real.measurable_sin.comp hc).pow_const 2)

lemma ceil_bounds (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    t ≤ x * ⌈t / x⌉₊ ∧ x * ⌈t / x⌉₊ < t + x := by
  have h1 := Nat.le_ceil (t / x)
  have h2 := Nat.ceil_lt_add_one (div_pos ht hx).le
  constructor
  · rw [div_le_iff₀ hx] at h1; linarith
  · have := mul_lt_mul_of_pos_left h2 hx
    rw [mul_add, mul_div_cancel₀ _ hx.ne', mul_one] at this; exact this


lemma integ_phi (α x : ℝ) (h1 : 1 < α) (h2 : α < 2) (hx : 0 < x) :
    IntegrableOn (fun t => φ α (x * ⌈t / x⌉₊)) (Ioi 0) := by
  refine Integrable.mono' (D_int α h1 h2) (phi_meas α x).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  obtain ⟨a, b⟩ := phi_le α h1 h2 t _ ht (ceil_bounds x t hx ht).1
  rw [Real.norm_of_nonneg a]; exact b

lemma sum_eq (α x : ℝ) (h1 : 1 < α) (h2 : α < 2) (hx : 0 < x) :
    HasSum (fun n : ℕ => x * φ α (x * ((n:ℝ) + 1))) (∫ t in Ioi 0, φ α (x * ⌈t / x⌉₊)) := by
  set s : ℕ → Set ℝ := fun n => Ioc (x * n) (x * ((n:ℝ) + 1)) with hs
  have hU : (⋃ n, s n) = Ioi 0 := by
    ext t; simp only [hs, mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n, h, _⟩; exact lt_of_le_of_lt (by positivity) h
    · intro ht
      obtain ⟨c1, c2⟩ := ceil_bounds x t hx ht
      have hpos : 1 ≤ ⌈t / x⌉₊ := Nat.ceil_pos.mpr (div_pos ht hx)
      have e : ((⌈t / x⌉₊ - 1 : ℕ) : ℝ) = (⌈t / x⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      refine ⟨⌈t / x⌉₊ - 1, ?_, ?_⟩
      · rw [e]; nlinarith
      · rw [e]; simpa using c1
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro n k hnk
    simp only [Function.onFun, hs]
    rw [Set.Ioc_disjoint_Ioc]
    rcases lt_or_gt_of_ne hnk with h | h
    · have h' : (n:ℝ) + 1 ≤ k := by exact_mod_cast h
      have : x * ((n:ℝ) + 1) ≤ x * k := mul_le_mul_of_nonneg_left h' hx.le
      exact le_trans (min_le_left _ _) (le_trans this (le_max_right _ _))
    · have h' : (k:ℝ) + 1 ≤ n := by exact_mod_cast h
      have : x * ((k:ℝ) + 1) ≤ x * n := mul_le_mul_of_nonneg_left h' hx.le
      exact le_trans (min_le_right _ _) (le_trans this (le_max_left _ _))
  have hint := integ_phi α x h1 h2 hx
  have H := hasSum_integral_iUnion (fun n => measurableSet_Ioc) hdisj (by rw [hU]; exact hint)
  rw [hU] at H
  have hn : ∀ n : ℕ, ∫ t in s n, φ α (x * ⌈t / x⌉₊) = x * φ α (x * ((n:ℝ) + 1)) := by
    intro n
    have : ∫ t in s n, φ α (x * ⌈t / x⌉₊) = ∫ t in s n, φ α (x * ((n:ℝ) + 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [hs, mem_Ioc] at ht
      have hc : ⌈t / x⌉₊ = n + 1 := by
        rw [Nat.ceil_eq_iff (by omega)]
        constructor
        · rw [lt_div_iff₀ hx]; push_cast; linarith
        · rw [div_le_iff₀ hx]; push_cast; linarith
      simp [hc]
    rw [this, setIntegral_const]
    simp only [hs, Real.volume_real_Ioc, smul_eq_mul]
    rw [max_eq_left (by nlinarith)]
    ring
  have hf : (fun n : ℕ => ∫ t in s n, φ α (x * ⌈t / x⌉₊)) =
      fun n : ℕ => x * φ α (x * ((n:ℝ) + 1)) := funext hn
  rw [hf] at H
  exact H


lemma summ (α : ℝ) (h1 : 1 < α) (x : ℝ) :
    Summable (fun n : ℕ => (n:ℝ) ^ (-α-1) * Real.sin ((n:ℝ) * x) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (show -α-1 < -1 by linarith))
  have : Real.sin ((n:ℝ) * x) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((n:ℝ) * x), sq_nonneg (Real.cos ((n:ℝ) * x))]
  have hp : 0 ≤ (n:ℝ) ^ (-α-1) := by positivity
  nlinarith

lemma tsum_div (α x : ℝ) (h1 : 1 < α) (hx : 0 < x) :
    (∑' n : ℕ, (n:ℝ) ^ (-α-1) * Real.sin ((n:ℝ) * x) ^ 2) / x ^ α =
      ∑' n : ℕ, x * φ α (x * ((n:ℝ) + 1)) := by
  rw [(summ α h1 x).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add]
  rw [← tsum_div_const]
  congr 1; funext n
  unfold φ; push_cast
  rw [Real.mul_rpow hx.le (by positivity)]
  have hxa : x * x ^ (-α-1) = (x ^ α)⁻¹ := by
    have e : x ^ (-α) = x ^ (1:ℝ) * x ^ (-α-1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [← Real.rpow_neg hx.le, e, Real.rpow_one]
  rw [div_eq_mul_inv, ← hxa, mul_comm x ((n:ℝ) + 1)]
  ring

lemma lim (α : ℝ) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (fun x => ∫ t in Ioi 0, φ α (x * ⌈t / x⌉₊)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi 0, φ α t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (D α)
    (Filter.Eventually.of_forall (fun x => (phi_meas α x).aestronglyMeasurable)) ?_
    (D_int α h1 h2) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    obtain ⟨a, b⟩ := phi_le α h1 h2 t _ ht (ceil_bounds x t hx ht).1
    rw [Real.norm_of_nonneg a]; exact b
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht' : 0 < t := ht
    have hcont : ContinuousAt (φ α) t := by
      unfold φ
      exact (Real.continuousAt_rpow_const _ _ (Or.inl ht'.ne')).mul
        ((Real.continuous_sin.pow 2).continuousAt)
    have hup : Tendsto (fun x : ℝ => t + x) (𝓝[>] 0) (𝓝 t) := by
      have : Tendsto (fun x : ℝ => t + x) (𝓝 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hconv : Tendsto (fun x : ℝ => x * (⌈t / x⌉₊ : ℝ)) (𝓝[>] 0) (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (ceil_bounds x t hx ht').1
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (ceil_bounds x t hx ht').2.le
    exact hcont.tendsto.comp hconv

lemma Cpos (α : ℝ) (h1 : 1 < α) (h2 : α < 2) : 0 < ∫ t in Ioi 0, φ α t := by
  have hm : Measurable (φ α) := by
    unfold φ
    exact (measurable_id.pow_const _).mul (Real.measurable_sin.pow_const 2)
  have hI : IntegrableOn (φ α) (Ioi 0) := by
    refine Integrable.mono' (D_int α h1 h2) hm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    obtain ⟨a, b⟩ := phi_le α h1 h2 t t ht le_rfl
    rw [Real.norm_of_nonneg a]; exact b
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun t ht => lt_trans zero_lt_one ht.1
  have hle : ∫ t in Ioc 1 2, φ α t ≤ ∫ t in Ioi 0, φ α t := by
    apply setIntegral_mono_set hI
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall (fun t ht => (phi_le α h1 h2 t t ht le_rfl).1)
    · exact hsub.eventuallyLE
  have hpos : 0 < ∫ t in Ioc 1 2, φ α t := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (hI.mono_set hsub)
    · intro t ht
      unfold φ
      have : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_gt_three])
      have : 0 < t ^ (-α-1) := Real.rpow_pos_of_pos (by linarith [ht.1]) _
      positivity
    · norm_num
  linarith

lemma sol : type_of% @OMA.S_mo_125813.main := by
  intro α h1 h2
  refine ⟨fun n => (n:ℝ) ^ (-α-1), fun n => by positivity, fun x => summ α h1 x,
    ∫ t in Ioi 0, φ α t, (Cpos α h1 h2).ne', ?_⟩
  refine (lim α h1 h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [tsum_div α x h1 hx, (sum_eq α x h1 h2 hx).tsum_eq]

end OMA.W95C

theorem OMA.solution : type_of% @OMA.S_mo_125813.main := OMA.W95C.sol
