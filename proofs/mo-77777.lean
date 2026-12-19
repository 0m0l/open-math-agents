import OMAStatements.S_mo_77777
import Mathlib

namespace OMA.W3018
open MeasureTheory Set Filter Topology
open OMA.S_mo_77777

lemma Q_mem {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    Q a b u ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hu
  unfold Q
  have h1u : 0 ≤ 1 - u := by linarith
  have h1u' : 1 - u ≤ 1 := by linarith
  have hA : 0 ≤ (1-u)^b⁻¹ := Real.rpow_nonneg h1u _
  have hB : (1-u)^b⁻¹ ≤ 1 := Real.rpow_le_one h1u h1u' (inv_nonneg.2 hb.le)
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one (by linarith) (by linarith)
    (inv_nonneg.2 ha.le)⟩

lemma F_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0:ℝ) 1) :
    F a b x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  unfold F
  have hA : 0 ≤ x^a := Real.rpow_nonneg h0 _
  have hB : x^a ≤ 1 := Real.rpow_le_one h0 h1 ha.le
  have hC : 0 ≤ (1 - x^a)^b := Real.rpow_nonneg (by linarith) _
  have hD : (1 - x^a)^b ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hb.le
  constructor <;> linarith

lemma Q_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Continuous (Q a b) := by
  unfold Q
  apply Continuous.rpow_const
  · exact continuous_const.sub ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (inv_nonneg.2 hb.le)))
  · intro _; exact Or.inr (inv_nonneg.2 ha.le)

lemma Q_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : StrictMonoOn (Q a b) (Icc 0 1) := by
  intro u hu v hv huv
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  unfold Q
  have h1 : (1 - v)^b⁻¹ < (1 - u)^b⁻¹ :=
    Real.rpow_lt_rpow (by linarith) (by linarith) (inv_pos.2 hb)
  have h2 : (1 - u)^b⁻¹ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.2 hb.le)
  exact Real.rpow_lt_rpow (by linarith) (by linarith) (inv_pos.2 ha)

lemma Q_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Q a b 0 = 0 := by
  unfold Q
  simp [Real.zero_rpow (inv_ne_zero ha.ne')]

lemma Q_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Q a b 1 = 1 := by
  unfold Q
  simp [Real.zero_rpow (inv_ne_zero hb.ne')]

lemma Q_F {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0:ℝ) 1) : Q a b (F a b x) = x := by
  obtain ⟨h0, h1⟩ := hx
  unfold Q F
  have hA : 0 ≤ x^a := Real.rpow_nonneg h0 _
  have hB : x^a ≤ 1 := Real.rpow_le_one h0 h1 ha.le
  rw [sub_sub_cancel, Real.rpow_rpow_inv (by linarith) hb.ne', sub_sub_cancel,
    Real.rpow_rpow_inv h0 ha.ne']

lemma Q_le_iff {a b u x : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) : Q a b u ≤ x ↔ u ≤ F a b x := by
  conv_lhs => rw [← Q_F ha hb hx]
  exact (Q_strictMonoOn ha hb).le_iff_le hu (F_mem ha hb hx)

lemma Qn_mem {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hu : u ∈ Icc (0:ℝ) 1) :
    (Q a b)^[n] u ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact Q_mem ha hb ih

lemma Fn_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    (F a b)^[n] x ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact F_mem ha hb ih

lemma Qn_le_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∀ u x : ℝ, u ∈ Icc (0:ℝ) 1 → x ∈ Icc (0:ℝ) 1 → ((Q a b)^[n] u ≤ x ↔ u ≤ (F a b)^[n] x) := by
  induction n with
  | zero => intro u x _ _; simp
  | succ n ih =>
    intro u x hu hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      Q_le_iff ha hb (Qn_mem ha hb n hu) hx]
    exact ih u (F a b x) hu (F_mem ha hb hx)

lemma Qn_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : Continuous ((Q a b)^[n]) :=
  (Q_cont ha hb).iterate n

lemma Qn_monoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    MonotoneOn ((Q a b)^[n]) (Icc 0 1) := by
  induction n with
  | zero => intro u _ v _ h; simpa using h
  | succ n ih =>
    intro u hu v hv h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Q_strictMonoOn ha hb).monotoneOn (Qn_mem ha hb n hu) (Qn_mem ha hb n hv) (ih hu hv h)

lemma Qn_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : (Q a b)^[n] 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Q_zero ha hb]

lemma Qn_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : (Q a b)^[n] 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Q_one ha hb]

end OMA.W3018
namespace OMA.W3018
open MeasureTheory Set Filter Topology
open OMA.S_mo_77777

lemma riemann {f : ℝ → ℝ} (hc : Continuous f) (hm : MonotoneOn f (Icc 0 1)) {N : ℕ}
    (hN : 0 < N) :
    (∑ i ∈ Finset.range N, f ((i:ℝ)/N)) / N ≤ ∫ u in (0:ℝ)..1, f u ∧
    ∫ u in (0:ℝ)..1, f u ≤ (∑ i ∈ Finset.range N, f ((i:ℝ)/N)) / N + (f 1 - f 0) / N := by
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 hN
  set a : ℕ → ℝ := fun i => (i:ℝ)/N with ha
  have hint : ∀ k < N, IntervalIntegrable f volume (a k) (a (k+1)) :=
    fun k _ => hc.intervalIntegrable _ _
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, hNr.ne']
  rw [ha0, haN] at hsplit
  have hstep : ∀ k, a (k+1) - a k = 1/N := by
    intro k; simp only [a]; push_cast; field_simp; ring
  have hle : ∀ k, a k ≤ a (k+1) := by
    intro k; have := hstep k; have : (0:ℝ) < 1/N := by positivity
    linarith
  have hmem : ∀ k ∈ Finset.range N, ∀ x ∈ Icc (a k) (a (k+1)), x ∈ Icc (0:ℝ) 1 := by
    intro k hk x hx
    have hk' : k + 1 ≤ N := Finset.mem_range.1 hk
    have h0 : 0 ≤ a k := by simp only [a]; positivity
    have h1 : a (k+1) ≤ 1 := by
      simp only [a]; rw [div_le_one hNr]; exact_mod_cast hk'
    exact ⟨h0.trans hx.1, hx.2.trans h1⟩
  have hlow : ∀ k ∈ Finset.range N, f (a k) / N ≤ ∫ x in a k..a (k+1), f x := by
    intro k hk
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => f (a k)) (g := f)
      (hle k) intervalIntegrable_const (hc.intervalIntegrable _ _)
      (fun x hx => hm (hmem k hk (a k) ⟨le_rfl, hle k⟩) (hmem k hk x hx) hx.1)
    rwa [intervalIntegral.integral_const, hstep k, smul_eq_mul, one_div_mul_eq_div] at this
  have hup : ∀ k ∈ Finset.range N, ∫ x in a k..a (k+1), f x ≤ f (a (k+1)) / N := by
    intro k hk
    have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => f (a (k+1))) (f := f)
      (hle k) (hc.intervalIntegrable _ _) intervalIntegrable_const
      (fun x hx => hm (hmem k hk x hx) (hmem k hk (a (k+1)) ⟨hle k, le_rfl⟩) hx.2)
    rwa [intervalIntegral.integral_const, hstep k, smul_eq_mul, one_div_mul_eq_div] at this
  constructor
  · rw [← hsplit, Finset.sum_div]; exact Finset.sum_le_sum hlow
  · rw [← hsplit]
    calc _ ≤ ∑ k ∈ Finset.range N, f (a (k+1)) / N := Finset.sum_le_sum hup
      _ = _ := by
        rw [← Finset.sum_div]
        have e1 := Finset.sum_range_succ (fun k => f (a k)) N
        have e2 := Finset.sum_range_succ' (fun k => f (a k)) N
        rw [haN] at e1
        rw [ha0] at e2
        rw [← add_div]
        congr 1
        have e3 : ∑ i ∈ Finset.range N, f ((i:ℝ) / N) = ∑ i ∈ Finset.range N, f (a i) := rfl
        rw [e3]
        linarith

lemma sum_two_mul (g : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range (2*M), g i = ∑ j ∈ Finset.range M, (g (2*j) + g (2*j+1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2*(M+1) = 2*M+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma riemann_double {f : ℝ → ℝ} (hm : MonotoneOn f (Icc 0 1)) {M : ℕ} (hM : 0 < M) :
    (∑ i ∈ Finset.range M, f ((i:ℝ)/M)) / M ≤
      (∑ i ∈ Finset.range (2*M), f ((i:ℝ)/((2*M : ℕ) : ℝ))) / ((2*M : ℕ) : ℝ) := by
  have hMr : (0:ℝ) < M := Nat.cast_pos.2 hM
  rw [sum_two_mul (fun i => f ((i:ℝ)/((2*M : ℕ) : ℝ)))]
  have key : ∀ j ∈ Finset.range M, 2 * f ((j:ℝ)/M) ≤
      f (((2*j : ℕ) : ℝ)/((2*M : ℕ) : ℝ)) + f (((2*j+1 : ℕ) : ℝ)/((2*M : ℕ) : ℝ)) := by
    intro j hj
    have hj' : j + 1 ≤ M := Finset.mem_range.1 hj
    have hjr : (j:ℝ) + 1 ≤ M := by exact_mod_cast hj'
    have e1 : ((2*j : ℕ) : ℝ)/((2*M : ℕ) : ℝ) = (j:ℝ)/M := by
      push_cast; field_simp
    have hmem1 : (j:ℝ)/M ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one hMr]; linarith⟩
    have hmem2 : ((2*j+1 : ℕ) : ℝ)/((2*M : ℕ) : ℝ) ∈ Icc (0:ℝ) 1 := by
      push_cast
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have hle : (j:ℝ)/M ≤ ((2*j+1 : ℕ) : ℝ)/((2*M : ℕ) : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ hMr (by positivity)]
      nlinarith
    rw [e1]
    have := hm hmem1 hmem2 hle
    linarith
  have := Finset.sum_le_sum key
  rw [← Finset.mul_sum] at this
  push_cast at this ⊢
  rw [div_le_div_iff₀ hMr (by positivity)]
  nlinarith

end OMA.W3018
namespace OMA.W3018
open MeasureTheory Set Filter Topology
open OMA.S_mo_77777

lemma f_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    Continuous (fun u => ((Q a b)^[n] u)^p) := (Qn_cont ha hb n).pow p

lemma f_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    MonotoneOn (fun u => ((Q a b)^[n] u)^p) (Icc 0 1) :=
  fun _ hu _ hv h => pow_le_pow_left₀ (Qn_mem ha hb n hu).1 (Qn_monoOn ha hb n hu hv h) p

lemma grid_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p N : ℕ) (hN : 0 < N) :
    grid a b n p N ≤ moment a b n p ∧ moment a b n p ≤ grid a b n p N + 1/N := by
  obtain ⟨h1, h2⟩ := riemann (f_cont ha hb n p) (f_mono ha hb n p) hN
  beta_reduce at h1 h2
  have hf1 : ((Q a b)^[n] 1)^p = 1 := by rw [Qn_one ha hb, one_pow]
  have hf0 : 0 ≤ ((Q a b)^[n] 0)^p := by rw [Qn_zero ha hb]; positivity
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 hN
  have h3 : (((Q a b)^[n] 1)^p - ((Q a b)^[n] 0)^p) / N ≤ 1 / N := by
    apply div_le_div_of_nonneg_right _ hNr.le; linarith
  unfold grid moment
  constructor <;> linarith

lemma moment_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) : 0 ≤ moment a b n p :=
  intervalIntegral.integral_nonneg zero_le_one
    (fun _ hu => pow_nonneg (Qn_mem ha hb n hu).1 p)

lemma moment_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) : moment a b n p ≤ 1 := by
  have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (1:ℝ))
    (f := fun u => ((Q a b)^[n] u)^p) zero_le_one
    ((f_cont ha hb n p).intervalIntegrable _ _) intervalIntegrable_const
    (fun _ hu => pow_le_one₀ (Qn_mem ha hb n hu).1 (Qn_mem ha hb n hu).2)
  unfold moment
  simpa using this

lemma grid_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p N : ℕ) : 0 ≤ grid a b n p N := by
  unfold grid
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 h
  apply div_nonneg _ hNr.le
  apply Finset.sum_nonneg
  intro i hi
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
  have hmem : (i:ℝ)/N ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [div_le_one hNr]; linarith⟩
  exact pow_nonneg (Qn_mem ha hb n hmem).1 p

lemma var_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n N : ℕ) (hN : 0 < N) :
    |V a b n - (grid a b n 2 N - (grid a b n 1 N)^2)| ≤ 2/N := by
  obtain ⟨h1, h2⟩ := grid_bounds ha hb n 1 N hN
  obtain ⟨h3, h4⟩ := grid_bounds ha hb n 2 N hN
  have h5 := moment_le_one ha hb n 1
  have h6 := grid_nonneg ha hb n 1 N
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hpos : (0:ℝ) < 1/N := by positivity
  unfold V
  have key : (moment a b n 1 - grid a b n 1 N) * (moment a b n 1 + grid a b n 1 N) ≤ 2/N := by
    calc _ ≤ (1/(N:ℝ)) * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) hpos.le
      _ = 2/(N:ℝ) := by ring
  have key2 : 0 ≤ (moment a b n 1 - grid a b n 1 N) * (moment a b n 1 + grid a b n 1 N) :=
    mul_nonneg (by linarith) (by linarith)
  have e : moment a b n 1 ^ 2 - grid a b n 1 N ^ 2 =
      (moment a b n 1 - grid a b n 1 N) * (moment a b n 1 + grid a b n 1 N) := by ring
  have h12 : 1/(N:ℝ) ≤ 2/N := div_le_div_of_nonneg_right (by norm_num) hNr.le
  rw [abs_le]
  constructor <;> linarith

lemma term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p m : ℕ) : 0 ≤ term a b n p m := by
  unfold term
  rw [sub_nonneg, pow_succ']
  exact riemann_double (f_mono ha hb n p) (pow_pos two_pos m)

lemma term_hasSum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) (hp : 0 < p) :
    HasSum (term a b n p) (moment a b n p) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (term_nonneg ha hb n p)]
  have hps : ∀ K, ∑ m ∈ Finset.range K, term a b n p m = grid a b n p (2^K) := by
    intro K
    unfold term
    rw [Finset.sum_range_sub (fun m => grid a b n p (2^m)) K]
    have : grid a b n p (2^0) = 0 := by
      simp [grid, Qn_zero ha hb, zero_pow hp.ne']
    rw [this, sub_zero]
  simp_rw [hps]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun K => moment a b n p - (1/2:ℝ)^K)
    (h := fun _ => moment a b n p)
  · have : Tendsto (fun K => (1/2:ℝ)^K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub this
  · exact tendsto_const_nhds
  · intro K
    have := (grid_bounds ha hb n p (2^K) (pow_pos two_pos K)).2
    have e : (1:ℝ)/((2^K : ℕ) : ℝ) = (1/2:ℝ)^K := by push_cast; rw [one_div_pow]
    rw [e] at this
    simp only
    linarith
  · intro K
    exact (grid_bounds ha hb n p (2^K) (pow_pos two_pos K)).1

lemma law_stats {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IsProbabilityMeasure (law a b n) ∧
    (∀ x ∈ Icc (0:ℝ) 1, (law a b n).real (Iic x) = (F a b)^[n] x) ∧
    (∀ p, (∫ x, x^p ∂law a b n) = moment a b n p) := by
  refine ⟨?_, ?_, ?_⟩
  · have : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
    exact Measure.isProbabilityMeasure_map (Qn_cont ha hb n).measurable.aemeasurable
  · intro x hx
    unfold law
    rw [Measure.real, Measure.map_apply (Qn_cont ha hb n).measurable measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (Qn_cont ha hb n).measurable)]
    have hset : (Q a b)^[n] ⁻¹' Iic x ∩ Icc 0 1 = Icc 0 ((F a b)^[n] x) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, (Qn_le_iff ha hb n u x ⟨h2, h3⟩ hx).1 h1⟩
      · rintro ⟨h2, h3⟩
        have hu : u ∈ Icc (0:ℝ) 1 := ⟨h2, h3.trans (Fn_mem ha hb n hx).2⟩
        exact ⟨(Qn_le_iff ha hb n u x hu hx).2 h3, hu.1, hu.2⟩
    rw [hset, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (Fn_mem ha hb n hx).1]
  · intro p
    unfold law moment
    rw [integral_map (Qn_cont ha hb n).measurable.aemeasurable
      (continuous_pow p).aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]

lemma stats {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : Stats a b n := by
  obtain ⟨h1, h2, h3⟩ := law_stats ha hb n
  exact ⟨h1, h2, h3, fun p hp => ⟨term_nonneg ha hb n p, term_hasSum ha hb n p hp⟩,
    fun N hN => ⟨fun p => grid_bounds ha hb n p N hN, var_bound ha hb n N hN⟩⟩

end OMA.W3018
namespace OMA.W3018
open MeasureTheory Set Filter Topology
open OMA.S_mo_77777

lemma Q_le_self {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (hu : u ∈ Icc (0:ℝ) 1) : Q a b u ≤ u := by
  obtain ⟨h0, h1⟩ := hu
  unfold Q
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have hA : (1-u)^(1:ℝ) ≤ (1-u)^b⁻¹ :=
    Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) (inv_nonneg.2 hb.le) hbi
  rw [Real.rpow_one] at hA
  have hB : 0 ≤ (1-u)^b⁻¹ := Real.rpow_nonneg (by linarith) _
  have hC : (1-u)^b⁻¹ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.2 hb.le)
  have hD : (1 - (1-u)^b⁻¹)^a⁻¹ ≤ (1 - (1-u)^b⁻¹)^(1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_one hai
  rw [Real.rpow_one] at hD
  linarith

lemma self_le_Q {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : 1 ≤ a) (hb1 : b ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) : u ≤ Q a b u := by
  obtain ⟨h0, h1⟩ := hu
  unfold Q
  have hbi : 1 ≤ b⁻¹ := (one_le_inv₀ hb).2 hb1
  have hai : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hA : (1-u)^b⁻¹ ≤ (1-u)^(1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_one hbi
  rw [Real.rpow_one] at hA
  have hB : 0 ≤ (1-u)^b⁻¹ := Real.rpow_nonneg (by linarith) _
  have hD : (1 - (1-u)^b⁻¹)^(1:ℝ) ≤ (1 - (1-u)^b⁻¹)^a⁻¹ :=
    Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) (inv_nonneg.2 ha.le) hai
  rw [Real.rpow_one] at hD
  linarith

lemma moment_succ_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hQ : ∀ u ∈ Icc (0:ℝ) 1, Q a b u ≤ u)
    (n p : ℕ) : moment a b (n+1) p ≤ moment a b n p := by
  unfold moment
  apply intervalIntegral.integral_mono_on zero_le_one
    ((f_cont ha hb (n+1) p).intervalIntegrable _ _) ((f_cont ha hb n p).intervalIntegrable _ _)
  intro u hu
  rw [Function.iterate_succ_apply']
  exact pow_le_pow_left₀ (Q_mem ha hb (Qn_mem ha hb n hu)).1 (hQ _ (Qn_mem ha hb n hu)) p

lemma moment_le_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hQ : ∀ u ∈ Icc (0:ℝ) 1, u ≤ Q a b u)
    (n p : ℕ) : moment a b n p ≤ moment a b (n+1) p := by
  unfold moment
  apply intervalIntegral.integral_mono_on zero_le_one
    ((f_cont ha hb n p).intervalIntegrable _ _) ((f_cont ha hb (n+1) p).intervalIntegrable _ _)
  intro u hu
  rw [Function.iterate_succ_apply']
  exact pow_le_pow_left₀ (Qn_mem ha hb n hu).1 (hQ _ (Qn_mem ha hb n hu)) p

lemma Q1_eq (a u : ℝ) : Q a 1 u = u^a⁻¹ := by
  unfold Q; rw [inv_one, Real.rpow_one, sub_sub_cancel]

lemma Q1n_eq (a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : (Q a 1)^[n] u = u^((a⁻¹)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Q1_eq, ← Real.rpow_mul hu, pow_succ]

lemma moment1 {a : ℝ} (ha : 0 < a) (n p : ℕ) : moment a 1 n p = a^n / (a^n + p) := by
  unfold moment
  have h : ∫ u in (0:ℝ)..1, ((Q a 1)^[n] u)^p = ∫ u in (0:ℝ)..1, u^((a⁻¹)^n * p) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp only
    rw [Q1n_eq a n hu.1, ← Real.rpow_natCast, ← Real.rpow_mul hu.1]
  have hpos : (0:ℝ) < (a⁻¹)^n * p + 1 := by positivity
  rw [h, integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow hpos.ne']
  have han : 0 < a^n := pow_pos ha n
  rw [inv_pow]
  field_simp
  ring

lemma V1 {a : ℝ} (ha : 0 < a) (n : ℕ) : V a 1 n = a^n / ((1+a^n)^2 * (2+a^n)) := by
  unfold V
  rw [moment1 ha, moment1 ha]
  have han := pow_pos ha n
  push_cast
  field_simp
  ring

lemma V1_sign {a : ℝ} (ha : 0 < a) (n : ℕ) : V a 1 n ≤ V a 1 (n+1) ↔
    0 ≤ (a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1))) := by
  rw [V1 ha, V1 ha]
  have hy : a^(n+1) = a * a^n := by rw [pow_succ]; ring
  rw [hy]
  have hx : 0 < a^n := pow_pos ha n
  set x := a^n
  have hax : 0 < a * x := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : a * x * ((1 + x) ^ 2 * (2 + x)) - x * ((1 + a * x) ^ 2 * (2 + a * x)) =
      x * ((a - 1) * (2 - x * (a * x) * (4 + x + a * x))) := by ring
  constructor
  · intro h
    have : 0 ≤ x * ((a - 1) * (2 - x * (a * x) * (4 + x + a * x))) := by linarith
    exact (mul_nonneg_iff_of_pos_left hx).1 this
  · intro h
    have := mul_nonneg hx.le h
    linarith

noncomputable def Qm (z : ℝ × ℝ) : ℝ → ℝ := Q (max z.1 (1/2)) (max z.2 (1/2))

lemma Qm_apply (z : ℝ × ℝ) (u : ℝ) :
    Qm z u = (1 - (1 - u)^((max z.2 (1/2))⁻¹))^((max z.1 (1/2))⁻¹) := rfl

lemma Qm_cont (n : ℕ) : Continuous (fun x : (ℝ × ℝ) × ℝ => (Qm x.1)^[n] x.2) := by
  induction n with
  | zero => simpa using continuous_snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply', Qm_apply]
    have h1 : Continuous (fun x : (ℝ × ℝ) × ℝ => (max x.1.1 (1/2))⁻¹) :=
      (continuous_fst.fst.max continuous_const).inv₀ (fun x => by positivity)
    have h2 : Continuous (fun x : (ℝ × ℝ) × ℝ => (max x.1.2 (1/2))⁻¹) :=
      (continuous_fst.snd.max continuous_const).inv₀ (fun x => by positivity)
    apply Continuous.rpow _ h1 (fun x => Or.inr (by positivity))
    exact continuous_const.sub (Continuous.rpow (continuous_const.sub ih) h2
      (fun x => Or.inr (by positivity)))

noncomputable def momentM (z : ℝ × ℝ) (n p : ℕ) : ℝ := ∫ u in (0:ℝ)..1, ((Qm z)^[n] u)^p

noncomputable def VM (z : ℝ × ℝ) (n : ℕ) : ℝ := momentM z n 2 - (momentM z n 1)^2

lemma momentM_cont (n p : ℕ) : Continuous (fun z => momentM z n p) := by
  unfold momentM
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z u => ((Qm z)^[n] u)^p) ((Qm_cont n).pow p) 0 1

lemma VM_cont (n : ℕ) : Continuous (fun z => VM z n) := by
  unfold VM
  exact (momentM_cont n 2).sub ((momentM_cont n 1).pow 2)

lemma V_eq_VM (z : ℝ × ℝ) (h1 : 1/2 < z.1) (h2 : 1/2 < z.2) (n : ℕ) : V z.1 z.2 n = VM z n := by
  have : Qm z = Q z.1 z.2 := by
    unfold Qm; rw [max_eq_left h1.le, max_eq_left h2.le]
  unfold V VM moment momentM
  rw [this]

lemma part3 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)),
    V z.1 z.2 1 < V z.1 z.2 2 ∧ V z.1 z.2 3 < V z.1 z.2 2 := by
  have hopen : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)), 1/2 < z.1 ∧ 1/2 < z.2 := by
    have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)), (1/2:ℝ) < z.1 :=
      continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
    have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)), (1/2:ℝ) < z.2 :=
      continuousAt_const.eventually_lt continuous_snd.continuousAt (by norm_num)
    filter_upwards [e1, e2] with z h1 h2 using ⟨h1, h2⟩
  have hv : ∀ n, VM ((4/5:ℝ), (1:ℝ)) n = (4/5:ℝ)^n / ((1+(4/5:ℝ)^n)^2 * (2+(4/5:ℝ)^n)) := by
    intro n
    have := V_eq_VM ((4/5:ℝ), (1:ℝ)) (by norm_num) (by norm_num) n
    simp only at this
    rw [← this, V1 (by norm_num)]
  have e1 := (VM_cont 1).continuousAt.eventually_lt (VM_cont 2).continuousAt
    (x₀ := ((4/5:ℝ), (1:ℝ))) (by rw [hv, hv]; norm_num)
  have e2 := (VM_cont 3).continuousAt.eventually_lt (VM_cont 2).continuousAt
    (x₀ := ((4/5:ℝ), (1:ℝ))) (by rw [hv, hv]; norm_num)
  filter_upwards [hopen, e1, e2] with z hz h1 h2
  rw [V_eq_VM z hz.1 hz.2, V_eq_VM z hz.1 hz.2, V_eq_VM z hz.1 hz.2]
  exact ⟨h1, h2⟩

end OMA.W3018

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  refine ⟨fun a b ha hb => ⟨fun n => OMA.W3018.stats ha hb n, ?_, ?_⟩,
    fun a ha n => ⟨fun p => OMA.W3018.moment1 ha n p, OMA.W3018.V1 ha n, OMA.W3018.V1_sign ha n⟩,
    OMA.W3018.part3⟩
  · intro ha1 hb1 p
    exact antitone_nat_of_succ_le (fun n => OMA.W3018.moment_succ_le ha hb
      (fun u hu => OMA.W3018.Q_le_self ha hb ha1 hb1 hu) n p)
  · intro ha1 hb1 p
    exact monotone_nat_of_le_succ (fun n => OMA.W3018.moment_le_succ ha hb
      (fun u hu => OMA.W3018.self_le_Q ha hb ha1 hb1 hu) n p)
