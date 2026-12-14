import OMAStatements.S_mo_86237
import Mathlib
namespace OMA.Aux86237
open Filter Topology

noncomputable def E (S : Set ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, Set.indicator {n : ℕ | n.Prime ∧ n ∈ S} (fun n : ℕ => (n : ℝ) ^ (-s)) n

def UD (S : Set ℕ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), E S s ≤ c * Real.log (1 / (s - 1)) + C

lemma ev12 : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s ∧ s < 2 := by
  have h : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [h] with s hs using hs

lemma summ_rpow {s : ℝ} (hs : 1 < s) : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) :=
  Real.summable_nat_rpow.mpr (by linarith)

lemma E_summ (S : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (Set.indicator {n : ℕ | n.Prime ∧ n ∈ S} (fun n : ℕ => (n : ℝ) ^ (-s))) :=
  (summ_rpow hs).indicator _

lemma E_nonneg (S : Set ℕ) (s : ℝ) : 0 ≤ E S s :=
  tsum_nonneg fun n => Set.indicator_nonneg (fun _ _ => by positivity) n

lemma E_mono {S T : Set ℕ} (h : ∀ p, p.Prime → p ∈ S → p ∈ T) {s : ℝ} (hs : 1 < s) :
    E S s ≤ E T s := by
  refine Summable.tsum_le_tsum (fun n => ?_) (E_summ S hs) (E_summ T hs)
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ => by positivity) n
  rintro p ⟨hp, h1⟩
  exact ⟨hp, h p hp h1⟩

lemma E_union (S T : Set ℕ) {s : ℝ} (hs : 1 < s) : E (S ∪ T) s ≤ E S s + E T s := by
  unfold E
  rw [← (E_summ S hs).tsum_add (E_summ T hs)]
  refine Summable.tsum_le_tsum (fun n => ?_) (E_summ _ hs) ((E_summ S hs).add (E_summ T hs))
  have : (0 : ℝ) ≤ (n : ℝ) ^ (-s) := by positivity
  classical
  rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  split_ifs <;> first | linarith | (exfalso; tauto)

lemma UD.mono {S T : Set ℕ} {c : ℝ} (hT : UD T c) (h : ∀ p, p.Prime → p ∈ S → p ∈ T) : UD S c := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, ?_⟩
  filter_upwards [hC, ev12] with s h1 h2 using (E_mono h h2.1).trans h1

lemma UD.union {S T : Set ℕ} {c d : ℝ} (hS : UD S c) (hT : UD T d) : UD (S ∪ T) (c + d) := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨D, hD⟩ := hT
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD, ev12] with s h1 h2 h3
  have := E_union S T h3.1
  linarith

lemma UD.empty : UD ∅ 0 := ⟨0, by
  refine Eventually.of_forall fun s => ?_
  simp [E]⟩

lemma UD.biUnion {ι : Type*} (t : Finset ι) (S : ι → Set ℕ) (c : ι → ℝ) (h : ∀ i ∈ t, UD (S i) (c i)) :
    UD {n | ∃ i ∈ t, n ∈ S i} (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using UD.empty
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self _ _)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono ?_
    rintro p - ⟨i, hi, hp⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inl hp
    · exact Or.inr ⟨i, hi, hp⟩

/-- finite sets do not matter -/
lemma UD.finite (n : ℕ) : UD {p | p ∣ n ∧ n ≠ 0} 0 := by
  classical
  refine ⟨∑ p ∈ n.divisors, 1, ?_⟩
  filter_upwards [ev12] with s hs
  unfold E
  rw [zero_mul, zero_add, tsum_eq_sum (s := n.divisors)]
  · refine Finset.sum_le_sum fun p hp => ?_
    by_cases h : p ∈ {m : ℕ | m.Prime ∧ m ∈ {p | p ∣ n ∧ n ≠ 0}}
    · rw [Set.indicator_of_mem h]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.1.one_le) (by linarith [hs.1])
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  · intro p hp
    refine Set.indicator_of_notMem (fun h => hp ?_) _
    exact Nat.mem_divisors.mpr h.2

/-- weighted multi-cover -/
lemma UD.cover {ι : Type*} (t : Finset ι) (S : ι → Set ℕ) (c : ι → ℝ) (h : ∀ i ∈ t, UD (S i) (c i))
    (k : ℕ) (hk : 0 < k) (U : Set ℕ)
    (hU : ∀ p, p.Prime → p ∈ U → ∃ t' ⊆ t, k ≤ t'.card ∧ ∀ i ∈ t', p ∈ S i) :
    UD U ((∑ i ∈ t, c i) / k) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  choose! C hC using h
  refine ⟨(∑ i ∈ t, C i) / k, ?_⟩
  have h2 : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ i ∈ t, E (S i) s ≤ c i * Real.log (1 / (s - 1)) + C i :=
    (Filter.eventually_all_finset t).mpr hC
  filter_upwards [h2, ev12] with s h3 hs
  have h4 : k * E U s ≤ ∑ i ∈ t, E (S i) s := by
    unfold E
    rw [← tsum_mul_left, ← Summable.tsum_finsetSum (fun i _ => E_summ (S i) hs.1)]
    refine Summable.tsum_le_tsum (fun n => ?_) ((E_summ U hs.1).mul_left _)
      (summable_sum fun i _ => E_summ (S i) hs.1)
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (-s) := by positivity
    by_cases hn : n ∈ {n : ℕ | n.Prime ∧ n ∈ U}
    · rw [Set.indicator_of_mem hn]
      obtain ⟨t', ht', hc, hi⟩ := hU n hn.1 hn.2
      calc (k : ℝ) * (n : ℝ) ^ (-s) ≤ t'.card * (n : ℝ) ^ (-s) := by gcongr
        _ = ∑ i ∈ t', Set.indicator {n : ℕ | n.Prime ∧ n ∈ S i} (fun n : ℕ => (n : ℝ) ^ (-s)) n := by
          rw [Finset.sum_congr rfl fun i h => Set.indicator_of_mem (show n ∈ {n : ℕ | n.Prime ∧ n ∈ S i} from ⟨hn.1, hi i h⟩) _]
          simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht' fun i _ _ =>
          Set.indicator_nonneg (fun _ _ => by positivity) n
    · rw [Set.indicator_of_notMem hn, mul_zero]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) n
  have h5 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h5
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hk', mul_comm]
  linarith

lemma E_lower : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), Real.log (1 / (s - 1)) ≤ E Set.univ s + C := by
  have hz : Tendsto (fun s : ℝ => ‖((s : ℂ) - 1) * riemannZeta s‖) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h1 := riemannZeta_residue_one.norm
    rw [norm_one] at h1
    have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.tendsto 1
        rw [Complex.ofReal_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [ev12] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have : s = 1 := by exact_mod_cast h
        linarith [hs.1]
    exact h1.comp h2
  have hz2 := hz.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  refine ⟨Real.log 2 + ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ), ?_⟩
  filter_upwards [hz2, ev12] with s h1 hs
  have hs1 : 0 < s - 1 := by linarith [hs.1]
  have h2 : 1 / (s - 1) / 2 ≤ ‖riemannZeta s‖ := by
    rw [norm_mul] at h1
    have : ‖(s : ℂ) - 1‖ = s - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hs1.le]
    rw [this] at h1
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hre : 1 < (s : ℂ).re := by simpa using hs.1
  rw [← riemannZeta_eulerProduct_exp_log hre, Complex.norm_exp] at h2
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_exp, Real.log_div (by positivity) (by norm_num)] at h3
  have hsum : Summable (fun p : Nat.Primes => -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ)))) := by
    have := (summable_riemannZetaSummand hre)
    have h4 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-(s : ℂ))) := by
      have h5 := (this.subtype {p : ℕ | p.Prime}).of_norm
      exact h5
    exact (Summable.clog_one_sub h4).neg
  rw [Complex.re_tsum hsum] at h3
  have hE : E Set.univ s = ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s) := by
    unfold E
    simp only [Set.mem_univ, and_true]
    exact (tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => (n : ℝ) ^ (-s))).symm
  have hs2 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) := (summ_rpow hs.1).subtype _
  have hs3' : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have hs3 : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-2 : ℝ)) := hs3'.subtype _
  have key : ∑' p : Nat.Primes, (-Complex.log (1 - (p : ℂ) ^ (-(s : ℂ)))).re
      ≤ ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-s) + ((p : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    refine Summable.tsum_le_tsum (fun p => ?_) (Complex.hasSum_re hsum.hasSum).summable (hs2.add hs3)
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have e : (1 : ℂ) - ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = ((1 - ((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity)]
      simp
    rw [e, Complex.neg_re, Complex.log_ofReal_re]
    set x := ((p : ℕ) : ℝ) ^ (-s) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hs.1])
    have hx2 : x ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
      have : ((p : ℕ) : ℝ) ^ (-2 : ℝ) = (((p : ℕ) : ℝ) ^ (-1 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [this]; gcongr
    have hx3 : x ≤ 1 / 2 := hx1.trans (by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hp2)
    have h6 : -Real.log (1 - x) ≤ x + x ^ 2 := by
      have h7 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
      have h8 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [sq_nonneg x]
      have h9 := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; linarith) 1
      simp at h9
      rw [abs_of_pos hx0, abs_le] at h9
      have : x ^ 2 / (1 - x) ≤ 2 * x^2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
      have h10 := Real.add_one_le_exp (x + x ^ 2)
      rw [neg_le]
      rw [Real.le_log_iff_exp_le (by linarith)]
      have h11 : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) := by
        have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x + x ^ 2 by positivity)
        have hh : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by nlinarith [pow_pos hx0 3, pow_pos hx0 2, pow_pos hx0 4, pow_pos hx0 5]
        exact hh.trans (mul_le_mul_of_nonneg_left this (by linarith))
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact h11
    exact h6.trans (by linarith)
  rw [hs2.tsum_add hs3, ← hE] at key
  have h7 : ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) :=
    Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) _ (fun _ => by positivity) hs3'
  linarith

lemma abel (b w : ℕ → ℝ) (C : ℝ) (hB : ∀ N, -C ≤ ∑ n ∈ Finset.range N, b n)
    (hw : ∀ n, w (n + 1) ≤ w n) (hw0 : ∀ n, 0 ≤ w n) (N : ℕ) :
    -C * w 0 ≤ ∑ n ∈ Finset.range N, b n * w n := by
  have : ∀ N, (∑ n ∈ Finset.range N, b n + C) * w N - C * w 0 ≤ ∑ n ∈ Finset.range N, b n * w n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hB (N + 1)
      rw [Finset.sum_range_succ] at h1 ⊢
      rw [Finset.sum_range_succ]
      nlinarith [hw N]
  have h2 := this N
  nlinarith [hB N, hw0 N]

open scoped Classical in
lemma nat_density (S : Set ℕ) (d : ℝ) (hd : 0 < d)
    (h : Tendsto (fun N : ℕ => ((((Finset.range (N + 3)).filter (fun p => p.Prime ∧ p ∈ S)).card : ℝ) /
          (Nat.primeCounting (N + 2) : ℝ))) atTop (𝓝 d)) :
    ∃ C : ℝ, ∀ s, 1 < s → d / 2 * E Set.univ s ≤ E S s + C := by
  let b : ℕ → ℝ := fun n => (if n.Prime ∧ n ∈ S then 1 else 0) - d / 2 * (if n.Prime then 1 else 0)
  have hb : ∀ N, ∑ n ∈ Finset.range (N + 3), b n =
      ((Finset.range (N + 3)).filter (fun p => p.Prime ∧ p ∈ S)).card - d / 2 * (Nat.primeCounting (N + 2) : ℝ) := by
    intro N
    simp only [b]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hev : ∀ᶠ N : ℕ in atTop, 0 ≤ ∑ n ∈ Finset.range (N + 3), b n := by
    filter_upwards [h.eventually (lt_mem_nhds (show d / 2 < d by linarith))] with N hN
    rw [hb]
    have hpos : (0 : ℝ) < Nat.primeCounting (N + 2) := by
      have : Nat.primeCounting 2 ≤ Nat.primeCounting (N + 2) := Nat.monotone_primeCounting (by omega)
      have h2 : Nat.primeCounting 2 = 1 := by decide
      exact_mod_cast (by omega : 0 < Nat.primeCounting (N + 2))
    rw [lt_div_iff₀ hpos] at hN
    exact sub_nonneg.mpr hN.le
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  have hfin : ∃ C : ℝ, 0 ≤ C ∧ ∀ N, -C ≤ ∑ n ∈ Finset.range N, b n := by
    refine ⟨∑ M ∈ Finset.range (N0 + 3), |∑ n ∈ Finset.range M, b n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun N => ?_⟩
    by_cases hN : N < N0 + 3
    · have := Finset.single_le_sum (f := fun M => |∑ n ∈ Finset.range M, b n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hN)
      have h3 := neg_abs_le (∑ n ∈ Finset.range N, b n)
      linarith
    · have := hN0 (N - 3) (by omega)
      rw [show N - 3 + 3 = N by omega] at this
      have h4 : 0 ≤ ∑ M ∈ Finset.range (N0 + 3), |∑ n ∈ Finset.range M, b n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  obtain ⟨C, hC0, hC⟩ := hfin
  refine ⟨C, fun s hs => ?_⟩
  let w : ℕ → ℝ := fun n => ((max n 1 : ℕ) : ℝ) ^ (-s)
  have hw : ∀ n, w (n + 1) ≤ w n := fun n => by
    simp only [w]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    exact_mod_cast max_le_max (Nat.le_succ n) le_rfl
  have h5 := abel b w C hC hw (fun n => by positivity)
  have hw0 : w 0 = 1 := by simp [w]
  rw [hw0, mul_one] at h5
  have hs1 := (E_summ S hs).hasSum.sub ((E_summ Set.univ hs).hasSum.mul_left (d / 2))
  have h6 : (fun n => b n * w n) = fun n => Set.indicator {n : ℕ | n.Prime ∧ n ∈ S} (fun n : ℕ => (n : ℝ) ^ (-s)) n - d / 2 * Set.indicator {n : ℕ | n.Prime ∧ n ∈ Set.univ} (fun n : ℕ => (n : ℝ) ^ (-s)) n := by
    funext n
    simp only [b, w, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    by_cases hp : n.Prime
    · rw [max_eq_left hp.one_le]
      split_ifs <;> simp_all <;> ring
    · simp [hp]
  rw [← h6] at hs1
  have h7 := ge_of_tendsto' hs1.tendsto_sum_nat h5
  change -C ≤ E S s - d / 2 * E Set.univ s at h7
  linarith

end OMA.Aux86237
namespace OMA.Aux86237
open Filter Topology

lemma term_real (f : ℕ → ℝ) (s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun n => (f n : ℂ)) (s : ℂ) n = ((f n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (neg_ne_zero.mpr hs)]
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv]
    simp

lemma LSeries_real (f : ℕ → ℝ) (s : ℝ) (hs : s ≠ 0) :
    LSeries (fun n => (f n : ℂ)) (s : ℂ) = ((∑' n : ℕ, f n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr fun n => term_real f s hs n

lemma summ_real {f : ℕ → ℝ} {s : ℝ} (hs : s ≠ 0)
    (h : LSeriesSummable (fun n => (f n : ℂ)) (s : ℂ)) : Summable (fun n : ℕ => f n * (n : ℝ) ^ (-s)) := by
  unfold LSeriesSummable at h
  rw [show LSeries.term (fun n => (f n : ℂ)) (s : ℂ) = fun n => ((f n * (n : ℝ) ^ (-s) : ℝ) : ℂ) from
    funext (term_real f s hs)] at h
  exact Complex.summable_ofReal.mp h

lemma UD_residue (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    UD {n | (n : ZMod q) = a} ((q.totient : ℝ)⁻¹) := by
  classical
  set S : Set ℕ := {n | (n : ZMod q) = a} with hS
  let ind : ℕ → ℝ := Set.indicator {n : ℕ | n.Prime ∧ n ∈ S} (fun _ => 1)
  have hind : ∀ n, 0 ≤ ind n ∧ ind n ≤ 1 := fun n => by
    simp only [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  let g : ℕ → ℂ := fun n : ℕ => ((ind n : ℝ) : ℂ)
  have habs : LSeries.abscissaOfAbsConv g ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_le_const
    refine ⟨1, fun n _ => ?_⟩
    simp only [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (hind n).1]
    exact (hind n).2
  have hlt : ∀ s : ℝ, 1 < s → LSeries.abscissaOfAbsConv g < (s : ℂ).re := fun s hs =>
    habs.trans_lt (by rw [Complex.ofReal_re]; exact_mod_cast hs)
  have hEh : ∀ s : ℝ, 1 < s → (LSeries g s).re = E S s := by
    intro s hs
    simp only [g]
    rw [LSeries_real ind s (by linarith), Complex.ofReal_re]
    unfold E
    refine tsum_congr fun n => ?_
    simp only [ind]
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  have hder : ∀ s : ℝ, 1 < s → HasDerivAt (fun x : ℝ => (LSeries g x).re) (-(LSeries (LSeries.logMul g) s)).re s :=
    fun s hs => (LSeries_hasDerivAt (hlt s hs)).real_of_complex
  have hlog : LSeries.logMul g = fun n : ℕ => ((Real.log n * ind n : ℝ) : ℂ) := by
    funext n
    simp [LSeries.logMul, g, Complex.natCast_log]
  have hbd : ∀ s : ℝ, 1 < s → (LSeries (LSeries.logMul g) s).re ≤
      (LSeries (fun n => ((ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ)) s).re := by
    intro s hs
    have h1 : LSeriesSummable (LSeries.logMul g) s := LSeriesSummable_logMul_of_lt_re (hlt s hs)
    have h2 : LSeriesSummable (fun n => ((ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ)) (s : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (by rw [Complex.ofReal_re]; exact_mod_cast hs))
    rw [hlog] at h1 ⊢
    rw [LSeries_real _ s (by linarith), LSeries_real _ s (by linarith), Complex.ofReal_re, Complex.ofReal_re]
    refine Summable.tsum_le_tsum (fun n => ?_) (summ_real (by linarith) h1) (summ_real (by linarith) h2)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases hn : n ∈ {n : ℕ | n.Prime ∧ n ∈ S}
    · have e1 : ind n = 1 := Set.indicator_of_mem hn _
      have e2 : ArithmeticFunction.vonMangoldt.residueClass a n = ArithmeticFunction.vonMangoldt n :=
        Set.indicator_of_mem hn.2 _
      rw [e1, e2, ArithmeticFunction.vonMangoldt_apply_prime hn.1, mul_one]
    · have e1 : ind n = 0 := Set.indicator_of_notMem hn _
      rw [e1, mul_zero]
      exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hcont : ContinuousOn (fun x : ℝ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (x : ℂ)) (Set.Icc 1 2) :=
    (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a).comp
      Complex.continuous_ofReal.continuousOn (fun x hx => by simpa using hx.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set c : ℝ := (q.totient : ℝ)⁻¹ with hc
  have hmain : ∀ s : ℝ, 1 < s → s ≤ 2 → (LSeries (LSeries.logMul g) s).re ≤ c / (s - 1) + C := by
    intro s hs hs2
    refine (hbd s hs).trans ?_
    have h3 := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha (show (s : ℂ) ∈ {s : ℂ | 1 < s.re} by simpa using hs)
    have h4 := (Complex.abs_re_le_norm _).trans (hC s ⟨hs.le, hs2⟩)
    simp only at h3
    rw [h3, Complex.sub_re] at h4
    have h5 : ((q.totient : ℂ)⁻¹ / ((s : ℂ) - 1)).re = c / (s - 1) := by
      rw [← Complex.ofReal_re (c / (s - 1)), hc]; push_cast; rfl
    rw [h5] at h4
    have := (abs_le.mp h4).2
    linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨E S 2 + 2 * C, ?_⟩
  filter_upwards [ev12] with s hs
  let G : ℝ → ℝ := fun x => (LSeries g x).re + c * Real.log (x - 1) + C * x
  have hG : ∀ x : ℝ, 1 < x → HasDerivAt G ((-(LSeries (LSeries.logMul g) x)).re + c * (1 / (x - 1)) + C * 1) x := by
    intro x hx
    refine ((hder x hx).fun_add (HasDerivAt.const_mul c ?_)).fun_add ((hasDerivAt_id' x).const_mul C)
    exact ((hasDerivAt_id' x).sub_const 1).log (by simp; linarith)
  have hmono : MonotoneOn G (Set.Icc s 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s 2)
      (fun x hx => (hG x (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hG x (hs.1.trans hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hG x (hs.1.trans hx.1)).deriv]
      have := hmain x (hs.1.trans hx.1) hx.2.le
      rw [Complex.neg_re, mul_one_div]
      linarith
  have hf := hmono ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2.le
  simp only [G] at hf
  rw [hEh s hs.1, hEh 2 (by norm_num)] at hf
  rw [one_div, Real.log_inv]
  norm_num at hf
  nlinarith [hs.1]

open NumberField in
lemma zeta_ge (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s)
    (h0 : dedekindZeta K s ≠ 0) (A : Finset (Ideal (𝓞 K))) :
    ∑ I ∈ A, ((Ideal.absNorm I : ℕ) : ℝ) ^ (-s) ≤ ‖dedekindZeta K s‖ := by
  classical
  let f : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hz : dedekindZeta K s = LSeries (fun n => (f n : ℂ)) (s : ℂ) := by
    unfold dedekindZeta
    simp [f]
  have hsm : LSeriesSummable (fun n => (f n : ℂ)) (s : ℂ) := by
    by_contra hcon
    exact h0 (hz.trans (tsum_eq_zero_of_not_summable hcon))
  have hsr := summ_real (by linarith) hsm
  rw [hz, LSeries_real f s (by linarith), Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
  rw [Finset.sum_comp (fun n : ℕ => (n : ℝ) ^ (-s)) (fun I : Ideal (𝓞 K) => Ideal.absNorm I)]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (hsr.sum_le_tsum (A.image fun I => Ideal.absNorm I) (fun n _ => by positivity))
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp only [f]
  norm_cast
  have hfin : Set.Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
  have : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = Set.ncard {I : Ideal (𝓞 K) | Ideal.absNorm I = n} := rfl
  rw [this, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ hfin
  intro I hI
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hI
  exact hI.2

open NumberField in
lemma zeta_prod (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s)
    (h0 : dedekindZeta K s ≠ 0) (X : Finset (Ideal (𝓞 K))) (hX : ∀ I ∈ X, (Ideal.absNorm I).Prime) :
    ∏ I ∈ X, (1 + ((Ideal.absNorm I : ℕ) : ℝ) ^ (-s)) ≤ ‖dedekindZeta K s‖ := by
  classical
  have hpr : ∀ I ∈ X, Prime I := by
    intro I hI
    have h1 : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hX I hI)
    refine Ideal.prime_of_isPrime ?_ h1
    rintro rfl
    have := hX _ hI
    rw [Ideal.absNorm_bot] at this
    exact Nat.not_prime_zero this
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn (fun Y : Finset (Ideal (𝓞 K)) => ∏ I ∈ Y, I) X.powerset := by
    have key : ∀ Y ⊆ X, ∀ I ∈ X, I ∣ (∏ J ∈ Y, J) → I ∈ Y := by
      intro Y hY I hI hd
      obtain ⟨J, hJ, hIJ⟩ := (hpr I hI).exists_mem_finset_dvd hd
      have := ((hpr I hI).dvd_prime_iff_associated (hpr J (hY hJ))).mp hIJ
      rw [associated_iff_eq] at this
      rw [this]; exact hJ
    intro Y hY Z hZ hYZ
    have hY' := Finset.mem_powerset.mp (Finset.mem_coe.mp hY)
    have hZ' := Finset.mem_powerset.mp (Finset.mem_coe.mp hZ)
    simp only at hYZ
    ext I
    constructor
    · intro hI
      exact key Z hZ' I (hY' hI) (hYZ ▸ Finset.dvd_prod_of_mem _ hI)
    · intro hI
      exact key Y hY' I (hZ' hI) (hYZ ▸ Finset.dvd_prod_of_mem _ hI)
  refine le_trans (le_of_eq ?_) (zeta_ge K s hs h0 (X.powerset.image fun Y => ∏ I ∈ Y, I))
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_prod, Nat.cast_prod, Real.finsetProd_rpow]
  exact fun _ _ => by positivity

open NumberField in
lemma UD_split (K : Type) [Field K] [NumberField K] (D : ℕ) (hD : 0 < D) (T : Set ℕ)
    (hT : ∀ p ∈ T, p.Prime → D ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p}) :
    UD T (1 / D) := by
  classical
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hJ : ∀ p : ℕ, ∃ J : Finset (Ideal (𝓞 K)), p.Prime → p ∈ T → J.card = D ∧ ∀ I ∈ J, Ideal.absNorm I = p := by
    intro p
    by_cases hp : p.Prime ∧ p ∈ T
    · have h1 := hT p hp.2 hp.1
      have hfin : Set.Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = p} := Ideal.finite_setOfPred_absNorm_eq p
      have h2 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} = hfin.toFinset.card :=
        Set.ncard_eq_toFinset_card _ hfin
      rw [h2] at h1
      obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq h1
      refine ⟨J, fun _ _ => ⟨hc, fun I hI => ?_⟩⟩
      simpa using hJ hI
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose J hJ using hJ
  have hlim := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hres := dedekindZeta_residue_pos K
  set r := dedekindZeta_residue K with hr
  rw [Complex.norm_real, Real.norm_of_nonneg hres.le] at hlim
  have hs3' : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨(Real.log (2 * r) + D * ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)) / D, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (show r < 2 * r by linarith)),
    hlim.eventually (lt_mem_nhds hres), ev12] with s h1 h2 hs
  have hs1 : 0 < s - 1 := by linarith [hs.1]
  have h0 : dedekindZeta K s ≠ 0 := by
    intro h
    rw [h, mul_zero, norm_zero] at h2
    exact lt_irrefl _ h2
  have hz : ‖dedekindZeta K s‖ ≤ 2 * r * (1 / (s - 1)) := by
    rw [norm_mul] at h1
    have : ‖(s : ℂ) - 1‖ = s - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hs1.le]
    rw [this] at h1
    rw [mul_one_div, le_div_iff₀ hs1]
    linarith
  have key : ∀ F : Finset ℕ, ∑ n ∈ F, Set.indicator {n : ℕ | n.Prime ∧ n ∈ T} (fun n : ℕ => (n : ℝ) ^ (-s)) n
      ≤ (Real.log (1 / (s - 1)) + Real.log (2 * r)) / D + ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) := by
    intro F
    let F' := F.filter fun n => n.Prime ∧ n ∈ T
    have e1 : ∑ n ∈ F, Set.indicator {n : ℕ | n.Prime ∧ n ∈ T} (fun n : ℕ => (n : ℝ) ^ (-s)) n
        = ∑ n ∈ F', (n : ℝ) ^ (-s) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Set.indicator_apply]
      rfl
    rw [e1]
    let X := F'.biUnion J
    have hF' : ∀ p ∈ F', p.Prime ∧ p ∈ T := fun p hp => (Finset.mem_filter.mp hp).2
    have hX := zeta_prod K s hs.1 h0 X (by
      intro I hI
      obtain ⟨p, hp, hI⟩ := Finset.mem_biUnion.mp hI
      rw [(hJ p (hF' p hp).1 (hF' p hp).2).2 I hI]
      exact (hF' p hp).1)
    have e2 : ∏ I ∈ X, (1 + ((Ideal.absNorm I : ℕ) : ℝ) ^ (-s)) = ∏ p ∈ F', (1 + (p : ℝ) ^ (-s)) ^ D := by
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun p hp => ?_
        obtain ⟨h3, h4⟩ := hJ p (hF' p hp).1 (hF' p hp).2
        rw [← h3, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun I hI => by rw [h4 I hI]
      · intro p hp p' hp' hne
        rw [Function.onFun, Finset.disjoint_left]
        intro I hI hI'
        exact hne (((hJ p (hF' p hp).1 (hF' p hp).2).2 I hI).symm.trans ((hJ p' (hF' p' hp').1 (hF' p' hp').2).2 I hI'))
    rw [e2] at hX
    have h5 := Real.log_le_log (Finset.prod_pos fun p _ => by positivity) (hX.trans hz)
    rw [Real.log_prod (fun p _ => by positivity), Real.log_mul (by positivity) (by positivity)] at h5
    have h6 : ∀ p ∈ F', D * ((p : ℝ) ^ (-s) - (p : ℝ) ^ (-2 : ℝ)) ≤ Real.log ((1 + (p : ℝ) ^ (-s)) ^ D) := by
      intro p hp
      rw [Real.log_pow]
      refine mul_le_mul_of_nonneg_left ?_ hD'.le
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hF' p hp).1.one_le
      set x := (p : ℝ) ^ (-s) with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hs.1])
      have hx2 : x ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
        have : (p : ℝ) ^ (-2 : ℝ) = ((p : ℝ) ^ (-1 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [this]; gcongr
      have h7 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
      have h8 : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
        have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
        rw [this, le_div_iff₀ (by linarith)]
        nlinarith [pow_nonneg hx0 3]
      linarith
    have h9 := (Finset.sum_le_sum h6).trans h5
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h9
    have h10 : ∑ p ∈ F', (p : ℝ) ^ (-2 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) :=
      hs3'.sum_le_tsum F' (fun n _ => by positivity)
    have h11 : ∑ p ∈ F', (p : ℝ) ^ (-s) - ∑ p ∈ F', (p : ℝ) ^ (-2 : ℝ) ≤ (Real.log (1 / (s - 1)) + Real.log (2 * r)) / D := by
      rw [le_div_iff₀ hD']; linarith
    linarith
  have hfin := (E_summ T hs.1).tsum_le_of_sum_le key
  refine hfin.trans (le_of_eq ?_)
  field_simp
  ring

end OMA.Aux86237
namespace OMA.Aux86237
open NumberField Pointwise

lemma root_eq {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] (l n : ℕ) (hl : 0 < l)
    (x y : R) (hx : x ^ l = n) (hy : y ^ l = n) (hP : ((l * n : ℕ) : R) ∉ P) (hxy : x - y ∈ P) : x = y := by
  by_contra hne
  apply hP
  have h1 := Commute.geom_sum₂_mul (Commute.all x y) l
  rw [hx, hy, sub_self, mul_eq_zero] at h1
  have h2 := h1.resolve_right (sub_ne_zero.mpr hne)
  have hm : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y := Ideal.Quotient.eq.mpr hxy
  have h3 := congrArg (Ideal.Quotient.mk P) h2
  rw [map_sum, map_zero] at h3
  simp only [map_mul, map_pow, hm] at h3
  have h4 : ∀ i ∈ Finset.range l, (Ideal.Quotient.mk P y) ^ i * (Ideal.Quotient.mk P y) ^ (l - 1 - i) = (Ideal.Quotient.mk P y) ^ (l - 1) := by
    intro i hi
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h5 : Ideal.Quotient.mk P y ^ l = (n : R ⧸ P) := by rw [← map_pow, hy, map_natCast]
  have h6 : (Ideal.Quotient.mk P y) ^ (l - 1) * (Ideal.Quotient.mk P y) = (n : R ⧸ P) := by
    rw [← pow_succ, Nat.sub_add_cancel hl, h5]
  rw [map_natCast, Nat.cast_mul, ← h6, ← mul_assoc, h3, zero_mul]

lemma split_count (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (l p : ℕ) (hl : 0 < l) (hp : p.Prime)
    (hlp : l ∣ p - 1) (R : Set K) (hR : Algebra.adjoin ℚ R = ⊤)
    (h : ∀ x ∈ R, ∃ n : ℕ, x ^ l = n ∧ ¬ p ∣ n ∧ p ∣ n ^ ((p - 1) / l) - 1) :
    Module.finrank ℚ K ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hlp' : ¬ p ∣ l := fun hd => by
    have h1 := Nat.le_of_dvd hl hd
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) hlp
    omega
  -- elements of R are integral
  have hfix : ∀ (P : Ideal (𝓞 K)) [P.IsPrime], (p : 𝓞 K) ∈ P → ∀ σ : Gal(K/ℚ),
      (∀ x : 𝓞 K, (x : K) ∈ R → σ • x - x ∈ P) → σ = 1 := by
    intro P _ hpP σ hσ
    have hnP : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ P := by
      intro n hn hnm
      have hc : IsCoprime (p : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
      obtain ⟨a, b, hab⟩ := hc
      have : (1 : 𝓞 K) ∈ P := by
        have h1 := P.add_mem (P.mul_mem_left (a : 𝓞 K) hpP) (P.mul_mem_left (b : 𝓞 K) hnm)
        have h2 : (a : 𝓞 K) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hab
        rwa [h2] at h1
      exact (Ideal.ne_top_iff_one P).mp (Ideal.IsPrime.ne_top inferInstance) this
    have hext : (σ : K ≃ₐ[ℚ] K).toAlgHom = AlgHom.id ℚ K := by
      refine AlgHom.ext_of_adjoin_eq_top hR ?_
      intro x hx
      obtain ⟨n, hn, hpn, -⟩ := h x hx
      have hint : IsIntegral ℤ x := by
        refine IsIntegral.of_pow hl ?_
        rw [hn]; exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ)))
      let x' : 𝓞 K := ⟨x, hint⟩
      have hx' : x' ^ l = n := by
        apply RingOfIntegers.ext
        push_cast
        exact hn
      have hsx : (σ • x') ^ l = n := by
        rw [← smul_pow', hx']
        apply RingOfIntegers.ext
        change σ ((n : 𝓞 K) : K) = ((n : 𝓞 K) : K)
        push_cast
        exact map_natCast σ n
      have h3 := root_eq P l n hl (σ • x') x' hsx hx'
        (hnP _ (fun hd => (hp.dvd_mul.mp hd).elim hlp' hpn)) (hσ x' hx)
      have h4 := congrArg (fun z : 𝓞 K => (z : K)) h3
      exact h4
    ext x
    exact DFunLike.congr_fun hext x
  have hnorm : ∀ (P : Ideal (𝓞 K)) [P.IsPrime], (p : 𝓞 K) ∈ P → Ideal.absNorm P = p := by
    intro P _ hpP
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mem_bot] at hpP
      exact hp.ne_zero (by exact_mod_cast hpP)
    have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
    have hfq : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
    have hunder : P.under ℤ = Ideal.span {(p : ℤ)} := by
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
      refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hpP
    have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
      rw [hunder, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P
    have hσ' : ∀ x : 𝓞 K, σ • x - x ^ p ∈ P := fun x => by
      have := hσ x
      rw [hcard] at this
      exact this
    have hone : σ = 1 := by
      refine hfix P hpP σ fun x hx => ?_
      obtain ⟨n, hn, hpn, hpow⟩ := h _ hx
      have hxl : x ^ l = n := by
        apply RingOfIntegers.ext
        push_cast
        exact hn
      have e : x ^ p - x = x * (((n ^ ((p - 1) / l) - 1 : ℕ)) : 𝓞 K) := by
        have hn1 : 1 ≤ n ^ ((p - 1) / l) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h0 => hpn (h0 ▸ dvd_zero _))
        rw [Nat.cast_sub hn1, Nat.cast_pow, ← hxl, ← pow_mul, Nat.mul_div_cancel' hlp, mul_sub,
          ← pow_succ', Nat.sub_add_cancel hp.one_le]
        simp
      have h5 : x ^ p - x ∈ P := by
        rw [e]
        refine P.mul_mem_left _ ?_
        obtain ⟨k, hk⟩ := hpow
        rw [hk, Nat.cast_mul]
        exact P.mul_mem_right _ hpP
      have := P.add_mem (hσ' x) h5
      simpa using this
    subst hone
    have hfrob : ∀ y : 𝓞 K ⧸ P, y ^ p = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have := hσ' x
      rw [one_smul] at this
      rw [← map_pow]
      exact (Ideal.Quotient.eq.mpr this).symm
    let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    have hle : Nat.card (𝓞 K ⧸ P) ≤ p := by
      have hX : (Polynomial.X ^ p - Polynomial.X : Polynomial (𝓞 K ⧸ P)) ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
      have h1 : (Finset.univ : Finset (𝓞 K ⧸ P)) ⊆ (Polynomial.X ^ p - Polynomial.X : Polynomial (𝓞 K ⧸ P)).roots.toFinset := by
        intro y _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hX]
        simp [hfrob y]
      have h2 := (Finset.card_le_card h1).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt] at h2
      rwa [Nat.card_eq_fintype_card]
    have hdvd : p ∣ Ideal.absNorm P := by
      have h1 : ((Ideal.absNorm P : ℤ)) ∈ P.under ℤ := by
        rw [Ideal.under_def, Ideal.mem_comap]
        simpa using Ideal.absNorm_mem P
      rw [hunder, Ideal.mem_span_singleton] at h1
      exact_mod_cast h1
    have h0 : Ideal.absNorm P ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hP0
    refine le_antisymm ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd)
    exact hle
  -- a prime over p
  have hunit : ¬ IsUnit (p : 𝓞 K) := by
    intro hu
    have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = 1 := by
      rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.absNorm_top]
    rw [Ideal.absNorm_span_natCast] at h1
    have := (Nat.pow_eq_one.mp h1).resolve_left hp.ne_one
    exact (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne' this
  obtain ⟨P, hPm, hPp⟩ := exists_max_ideal_of_mem_nonunits hunit
  have : P.IsPrime := hPm.isPrime
  have hPn := hnorm P hPp
  have hmemσ : ∀ σ : Gal(K/ℚ), (p : 𝓞 K) ∈ σ • P := by
    intro σ
    have h1 := Ideal.smul_mem_pointwise_smul σ _ P hPp
    have h2 : σ • (p : 𝓞 K) = p := by
      apply RingOfIntegers.ext
      change σ ((p : 𝓞 K) : K) = ((p : 𝓞 K) : K)
      push_cast
      exact map_natCast σ p
    rwa [h2] at h1
  rw [← IsGalois.card_aut_eq_finrank]
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := Ideal.finite_setOfPred_absNorm_eq p
  refine Nat.card_le_card_of_injective (fun σ : Gal(K/ℚ) => (⟨σ • P, hnorm (σ • P) (hmemσ σ)⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = p})) ?_
  intro σ τ hst
  have hst' : σ • P = τ • P := congrArg Subtype.val hst
  have hst2 : (τ⁻¹ * σ) • P = P := by rw [mul_smul, hst', inv_smul_smul]
  have : τ⁻¹ * σ = 1 := by
    refine hfix P hPp _ fun x _ => ?_
    -- x is congruent to an integer
    have hint : ∃ k : ℤ, x - k ∈ P := by
      have hpr : Nat.card (𝓞 K ⧸ P) = p := hPn
      have : Fact (Nat.card (𝓞 K ⧸ P)).Prime := ⟨by rw [hpr]; exact hp⟩
      have h1 := (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ P)).eq_bot_or_eq_top_of_prime_card
      have h2 : AddSubgroup.zmultiples (1 : 𝓞 K ⧸ P) = ⊤ := by
        refine h1.resolve_left ?_
        rw [AddSubgroup.zmultiples_eq_bot]
        have := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top (I := P) inferInstance)
        exact one_ne_zero
      have h3 : Ideal.Quotient.mk P x ∈ AddSubgroup.zmultiples (1 : 𝓞 K ⧸ P) := by rw [h2]; trivial
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h3
      refine ⟨k, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hk]
      simp
    obtain ⟨k, hk⟩ := hint
    have h4 := Ideal.smul_mem_pointwise_smul (τ⁻¹ * σ) _ P hk
    rw [hst2, smul_sub] at h4
    have h5 : (τ⁻¹ * σ) • (k : 𝓞 K) = k := by
      apply RingOfIntegers.ext
      change (τ⁻¹ * σ) ((k : 𝓞 K) : K) = ((k : 𝓞 K) : K)
      push_cast
      exact map_intCast (τ⁻¹ * σ) k
    rw [h5] at h4
    have := P.sub_mem h4 hk
    simpa using this
  exact (inv_mul_eq_one.mp this).symm

lemma kummer_rank (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (l : ℕ) (hl : l.Prime)
    (z : K) (hz : IsPrimitiveRoot z l) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (t : ι → K) (ht : ∀ i, t i ^ l = m i)
    (hind : ∀ a b : ι → Fin l, (∃ y : ℚ, ∏ i, (m i : ℚ) ^ (a i : ℕ) = y ^ l * ∏ i, (m i : ℚ) ^ (b i : ℕ)) → a = b) :
    (l - 1) * l ^ Fintype.card ι ≤ Module.finrank ℚ K := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  let F := IntermediateField.adjoin ℚ {z}
  have hFr : Module.finrank ℚ F = l - 1 := by
    have hzi : IsIntegral ℚ z := hz.isIntegral hl.pos |>.tower_top
    rw [IntermediateField.adjoin.finrank hzi, ← Polynomial.cyclotomic_eq_minpoly_rat hz hl.pos,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hl]
  rw [← Module.finrank_mul_finrank ℚ F K, hFr]
  refine Nat.mul_le_mul_left _ ?_
  have ht0 : ∀ i, t i ≠ 0 := fun i h0 => by
    have := ht i
    rw [h0, zero_pow hl.ne_zero] at this
    exact (hm i).ne' (by exact_mod_cast this.symm)
  let v : (ι → Fin l) → K := fun e => ∏ i, t i ^ (e i : ℕ)
  have hv0 : ∀ e, v e ≠ 0 := fun e => Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ht0 i)
  have hvl : ∀ e, v e ^ l = algebraMap ℚ K (∏ i, (m i : ℚ) ^ (e i : ℕ)) := by
    intro e
    simp only [v]
    rw [← Finset.prod_pow, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, ht]
    simp
  have hq0 : ∀ e : ι → Fin l, (∏ i, (m i : ℚ) ^ (e i : ℕ)) ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by exact_mod_cast (hm i).ne')
  -- trace vanishing
  have htr : ∀ a b : ι → Fin l, a ≠ b → Algebra.trace F K (v a / v b) = 0 := by
    intro a b hab
    set x := v a / v b with hx
    set q : ℚ := (∏ i, (m i : ℚ) ^ (a i : ℕ)) / ∏ i, (m i : ℚ) ^ (b i : ℕ) with hq
    have hxl : x ^ l = algebraMap ℚ K q := by
      rw [hx, div_pow, hvl, hvl, hq, map_div₀]
    have hx0 : x ≠ 0 := div_ne_zero (hv0 a) (hv0 b)
    have hqne : q ≠ 0 := div_ne_zero (hq0 a) (hq0 b)
    have hxF : x ∉ Set.range (algebraMap F K) := by
      rintro ⟨w, hw⟩
      have hwl : w ^ l = algebraMap ℚ F q := by
        apply (algebraMap F K).injective
        rw [map_pow, hw, hxl, ← IsScalarTower.algebraMap_apply]
      have hN := congrArg (Algebra.norm ℚ) hwl
      rw [map_pow, Algebra.norm_algebraMap, hFr] at hN
      set N := Algebra.norm ℚ w
      have hN0 : N ≠ 0 := by
        intro h0
        rw [h0, zero_pow hl.ne_zero] at hN
        exact pow_ne_zero _ hqne hN.symm
      apply hab
      apply hind
      refine ⟨q / N, ?_⟩
      have h1 : q = (q / N) ^ l := by
        rw [div_pow, hN, eq_div_iff (pow_ne_zero _ hqne), ← pow_succ', Nat.sub_add_cancel hl.one_le]
      rw [← h1, hq, div_mul_cancel₀ _ (hq0 b)]
    rw [IsGalois.mem_range_algebraMap_iff_fixed] at hxF
    push Not at hxF
    obtain ⟨σ, hσ⟩ := hxF
    have h2 : (σ x / x) ^ l = 1 := by
      rw [div_pow, ← map_pow, hxl, IsScalarTower.algebraMap_apply ℚ F K, AlgEquiv.commutes, div_self]
      exact (map_ne_zero _).mpr ((map_ne_zero _).mpr hqne)
    obtain ⟨c, -, hc⟩ := hz.eq_pow_of_pow_eq_one h2
    let zF : F := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
    have h3 : σ x = (zF ^ c) • x := by
      rw [Algebra.smul_def, map_pow]
      change σ x = z ^ c * x
      rw [hc, div_mul_cancel₀ _ hx0]
    have h4 := Algebra.trace_eq_of_algEquiv σ x
    rw [h3, map_smul, smul_eq_mul] at h4
    have h5 : (zF ^ c - 1) * Algebra.trace F K x = 0 := by rw [sub_mul, h4, one_mul, sub_self]
    refine (mul_eq_zero.mp h5).resolve_left fun h6 => hσ ?_
    rw [h3, sub_eq_zero.mp h6, one_smul]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e
    have h1 : ∑ i, g i • (v i / v e) = 0 := by
      have : ∑ i, g i • (v i / v e) = (∑ i, g i • v i) / v e := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_div_assoc]
      rw [this, hg, zero_div]
    have h2 := congrArg (Algebra.trace F K) h1
    rw [map_sum, map_zero, Finset.sum_eq_single e] at h2
    · rw [map_smul, div_self (hv0 e), smul_eq_mul] at h2
      refine (mul_eq_zero.mp h2).resolve_right ?_
      have : Algebra.trace F K (algebraMap F K 1) = Module.finrank F K • (1 : F) := Algebra.trace_algebraMap _
      rw [map_one] at this
      rw [this, nsmul_eq_mul, mul_one]
      exact_mod_cast (Module.finrank_pos (R := F) (M := K)).ne'
    · intro b _ hb
      rw [map_smul, htr b e hb, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have := hli.fintype_card_le_finrank
  simpa using this

lemma UD_kummer_aux (Q : Polynomial ℚ) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Polynomial.IsSplittingField ℚ K Q] (l : ℕ) (hl : l.Prime) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hQ : Q = (Polynomial.X ^ l - 1) * ∏ i, (Polynomial.X ^ l - Polynomial.C (m i : ℚ)))
    (hind : ∀ a b : ι → Fin l, (∃ y : ℚ, ∏ i, (m i : ℚ) ^ (a i : ℕ) = y ^ l * ∏ i, (m i : ℚ) ^ (b i : ℕ)) → a = b) :
    UD {p : ℕ | l ∣ p - 1 ∧ ∀ i, ¬ p ∣ m i ∧ p ∣ m i ^ ((p - 1) / l) - 1}
      (1 / ((l - 1 : ℕ) * (l : ℝ) ^ Fintype.card ι)) := by
  classical
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    exact mul_ne_zero (by simpa using Polynomial.X_pow_sub_C_ne_zero hl.pos (1:ℚ))
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_pow_sub_C_ne_zero hl.pos _)
  have hspl : (Q.map (algebraMap ℚ K)).Splits := Polynomial.IsSplittingField.splits K Q
  have hQ0' : Q.map (algebraMap ℚ K) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hQ0
  have hroot : ∀ g : Polynomial ℚ, g ∣ Q → g.degree ≠ 0 → ∃ x : K, (g.map (algebraMap ℚ K)).eval x = 0 := by
    intro g hg hd
    exact (hspl.of_dvd hQ0' (Polynomial.map_dvd _ hg)).exists_eval_eq_zero (by rwa [Polynomial.degree_map])
  obtain ⟨z, hz⟩ := hroot (Polynomial.cyclotomic l ℚ)
    (by rw [hQ]; exact (Polynomial.cyclotomic.dvd_X_pow_sub_one l ℚ).trans (dvd_mul_right _ _))
    (by
      rw [Polynomial.degree_cyclotomic, Nat.totient_prime hl]
      have := hl.two_le
      exact_mod_cast (by omega : l - 1 ≠ 0))
  have hzp : IsPrimitiveRoot z l := by
    have : NeZero (l : K) := ⟨by exact_mod_cast hl.ne_zero⟩
    rw [Polynomial.map_cyclotomic] at hz
    exact Polynomial.isRoot_cyclotomic_iff.mp hz
  have ht : ∀ i, ∃ x : K, x ^ l = m i := by
    intro i
    obtain ⟨x, hx⟩ := hroot (Polynomial.X ^ l - Polynomial.C (m i : ℚ))
      (by rw [hQ]; exact (Finset.dvd_prod_of_mem (fun i => Polynomial.X ^ l - Polynomial.C (m i : ℚ)) (Finset.mem_univ i)).trans (dvd_mul_left _ _))
      (by rw [Polynomial.degree_X_pow_sub_C hl.pos]; exact_mod_cast hl.ne_zero)
    refine ⟨x, ?_⟩
    simpa [sub_eq_zero] using hx
  choose t ht using ht
  have hrank := kummer_rank K l hl z hzp m hm t ht hind
  have hmain := UD_split K ((l - 1) * l ^ Fintype.card ι)
    (Nat.mul_pos (by have := hl.two_le; omega) (pow_pos hl.pos _))
    {p : ℕ | l ∣ p - 1 ∧ ∀ i, ¬ p ∣ m i ∧ p ∣ m i ^ ((p - 1) / l) - 1} (by
      rintro p ⟨h1, h2⟩ hp
      refine hrank.trans (split_count K l p hl.pos hp h1 (Q.rootSet K)
        (Polynomial.IsSplittingField.adjoin_rootSet K Q) ?_)
      intro x hx
      have hx' := (Polynomial.mem_rootSet.mp hx).2
      simp only [hQ, map_mul, map_prod, map_sub, map_pow, Polynomial.aeval_X, map_one, Polynomial.aeval_C] at hx'
      rcases mul_eq_zero.mp hx' with h3 | h3
      · refine ⟨1, by simpa [sub_eq_zero] using h3, hp.one_lt.ne' ∘ Nat.dvd_one.mp, by simp⟩
      · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h3
        exact ⟨m i, by simpa [sub_eq_zero] using hi, h2 i⟩)
  simpa using hmain

lemma UD_kummer (l : ℕ) (hl : l.Prime) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hind : ∀ a b : ι → Fin l, (∃ y : ℚ, ∏ i, (m i : ℚ) ^ (a i : ℕ) = y ^ l * ∏ i, (m i : ℚ) ^ (b i : ℕ)) → a = b) :
    UD {p : ℕ | l ∣ p - 1 ∧ ∀ i, ¬ p ∣ m i ∧ p ∣ m i ^ ((p - 1) / l) - 1}
      (1 / ((l - 1 : ℕ) * (l : ℝ) ^ Fintype.card ι)) := by
  let Q : Polynomial ℚ := (Polynomial.X ^ l - 1) * ∏ i, (Polynomial.X ^ l - Polynomial.C (m i : ℚ))
  obtain ⟨K, fK, aK, hs⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K), Polynomial.IsSplittingField ℚ K Q :=
    ⟨Q.SplittingField, inferInstance, inferInstance, Polynomial.IsSplittingField.splittingField Q⟩
  have hc : CharZero K := algebraRat.charZero K
  have hfd : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K Q
  have hn : Normal ℚ K := Normal.of_isSplittingField Q
  have e : aK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : IsGalois ℚ K := ⟨⟩
  exact UD_kummer_aux Q K l hl m hm rfl hind

end OMA.Aux86237
namespace OMA.Aux86237
open Filter Topology

lemma UD.weaken {S : Set ℕ} {c d : ℝ} (h : UD S c) (hcd : c ≤ d) : UD S d := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, ev12] with s h1 h2
  have h3 : 0 ≤ Real.log (1 / (s - 1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h2.1])]
    linarith [h2.2]
  nlinarith

/-- `v` records discrete logarithms modulo `l` -/
def Lg {r : ℕ} (q : Fin r → ℕ) (l p : ℕ) (v : Fin r → ZMod l) : Prop :=
  ∀ a : Fin r → ℕ, ∑ i, (a i : ZMod l) * v i = 0 → p ∣ (∏ i, q i ^ a i) ^ ((p - 1) / l) - 1

lemma UD_line {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (l : ℕ) (hl : l.Prime) (w : Fin r → ZMod l) (hw : w ≠ 0) :
    UD {p : ℕ | l ∣ p - 1 ∧ (∀ i, ¬ p ∣ q i) ∧ ∃ u : ZMod l, Lg q l p (u • w)}
      (1 / ((l - 1 : ℕ) * (l : ℝ) ^ (r - 1))) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hw
  simp only [Pi.zero_apply] at hi0
  let k : Fin r → ℕ := fun j => (-(w j) / w i0).val
  let m : {j : Fin r // j ≠ i0} → ℕ := fun j => q j.1 * q i0 ^ k j.1
  have hm : ∀ j, 0 < m j := fun j => Nat.mul_pos (hq _).pos (pow_pos (hq _).pos _)
  have hcard : Fintype.card {j : Fin r // j ≠ i0} = r - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have hval : ∀ (a : {j : Fin r // j ≠ i0} → Fin l) (j : {j : Fin r // j ≠ i0}),
      padicValRat (q j.1) (∏ i, (m i : ℚ) ^ (a i : ℕ)) = (a j : ℕ) := by
    intro a j
    have : Fact (q j.1).Prime := ⟨hq _⟩
    have hgen : ∀ t : Finset {j : Fin r // j ≠ i0}, padicValRat (q j.1) (∏ i ∈ t, (m i : ℚ) ^ (a i : ℕ)) = if j ∈ t then ((a j : ℕ) : ℤ) else 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        have hmi : (m i : ℚ) ≠ 0 := by exact_mod_cast (hm i).ne'
        rw [Finset.prod_insert hi, padicValRat.mul (pow_ne_zero _ hmi)
          (Finset.prod_ne_zero_iff.mpr fun i' _ => pow_ne_zero _ (by exact_mod_cast (hm i').ne')), ih,
          padicValRat.pow]
        have hmv : padicValRat (q j.1) (m i : ℚ) = if i = j then 1 else 0 := by
          have : Fact (q i0).Prime := ⟨hq _⟩
          rw [padicValRat.of_nat]
          have h1 : padicValNat (q j.1) (m i) = padicValNat (q j.1) (q i.1) := by
            simp only [m]
            rw [padicValNat.mul (hq _).ne_zero (pow_ne_zero _ (hq _).ne_zero), padicValNat.pow,
              padicValNat_primes (p := q j.1) (q := q i0) (by intro h; exact j.2 (hinj h))]
            simp
          rw [h1]
          split_ifs with hij
          · subst hij; simp
          · have : Fact (q i.1).Prime := ⟨hq _⟩
            rw [padicValNat_primes (p := q j.1) (q := q i.1) (by intro h; exact hij (Subtype.ext (hinj h)).symm)]
            rfl
        rw [hmv]
        by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hij, Ne.symm hij]
    simpa using hgen Finset.univ
  have hind : ∀ a b : {j : Fin r // j ≠ i0} → Fin l, (∃ y : ℚ, ∏ i, (m i : ℚ) ^ (a i : ℕ) = y ^ l * ∏ i, (m i : ℚ) ^ (b i : ℕ)) → a = b := by
    rintro a b ⟨y, hy⟩
    have hne : ∀ a : {j : Fin r // j ≠ i0} → Fin l, (∏ i, (m i : ℚ) ^ (a i : ℕ)) ≠ 0 := fun a =>
      Finset.prod_ne_zero_iff.mpr fun i' _ => pow_ne_zero _ (by exact_mod_cast (hm i').ne')
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hl.ne_zero, zero_mul] at hy
      exact hne a hy
    funext j
    have : Fact (q j.1).Prime := ⟨hq _⟩
    have h1 := congrArg (padicValRat (q j.1)) hy
    rw [padicValRat.mul (pow_ne_zero _ hy0) (hne b), hval, hval, padicValRat.pow] at h1
    have h2 : ((a j : ℕ) : ℤ) ≡ (b j : ℕ) [ZMOD l] := by
      rw [h1]; simp [Int.ModEq]
    have h3 := (Int.natCast_modEq_iff.mp h2)
    exact Fin.ext (h3.eq_of_lt_of_lt (a j).2 (b j).2)
  have hmain := UD_kummer l hl m hm hind
  rw [hcard] at hmain
  refine hmain.mono ?_
  rintro p hp ⟨h1, h2, u, hu⟩
  refine ⟨h1, fun j => ⟨?_, ?_⟩⟩
  · intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact h2 _ h
    · exact h2 _ (hp.dvd_of_dvd_pow h)
  · have := hu (fun i => if i = j.1 then 1 else if i = i0 then k j.1 else 0) (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨j.2.symm, Finset.mem_univ i0⟩),
        Finset.sum_eq_zero (s := (Finset.univ.erase j.1).erase i0)]
      · simp only [if_true, if_neg j.2.symm, Pi.smul_apply, smul_eq_mul, k]
        rw [ZMod.natCast_val, ZMod.cast_id]
        field_simp
        simp
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        simp [hi.1, hi.2])
    convert this using 3
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨j.2.symm, Finset.mem_univ i0⟩),
        Finset.prod_eq_one (s := (Finset.univ.erase j.1).erase i0)]
    · simp [m, j.2.symm]
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      simp [hi.1, hi.2]

lemma UD_quadric {r : ℕ} (hr : 2 ≤ r) (q : Fin r → ℕ) (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (l : ℕ) (hl : l.Prime) (f : MvPolynomial (Fin r) (ZMod l)) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ 2)
    (hhom : ∀ (u : ZMod l) (v : Fin r → ZMod l), MvPolynomial.eval v f = 0 → MvPolynomial.eval (u • v) f = 0) :
    UD {p : ℕ | l ∣ p - 1 ∧ (∀ i, ¬ p ∣ q i) ∧ ∃ v, Lg q l p v ∧ MvPolynomial.eval v f = 0}
      (3 / ((l : ℝ) - 1) ^ 2) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  let e : Fin r → ZMod l := Pi.single ⟨0, by omega⟩ 1
  have he : e ≠ 0 := by simp [e]
  let line : (Fin r → ZMod l) → Finset (Fin r → ZMod l) := fun v => (Finset.univ.filter fun u : ZMod l => u ≠ 0).image fun u => u • v
  have hline : ∀ v, v ≠ 0 → (line v).card = l - 1 := by
    intro v hv
    simp only [line]
    rw [Finset.card_image_of_injective _ (fun a b h => smul_left_injective _ hv h), Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let Z : Finset (Fin r → ZMod l) := Finset.univ.filter fun v => MvPolynomial.eval v f = 0
  let t : Finset (Fin r → ZMod l) := (Z.filter fun v => v ≠ 0) ∪ line e
  have ht0 : ∀ w ∈ t, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact smul_ne_zero (Finset.mem_filter.mp hu).2 he
  have hl2 := hl.two_le
  have hZ : Z.card ≤ 2 * l ^ (r - 1) := by
    have h1 := MvPolynomial.schwartz_zippel_totalDegree hf (Finset.univ : Finset (ZMod l))
    rw [Fintype.piFinset_univ, Finset.card_univ, ZMod.card] at h1
    have hlpos : (0 : NNRat) < l := by exact_mod_cast hl.pos
    rw [div_le_div_iff₀ (by positivity) hlpos] at h1
    have h2 : Z.card * l ≤ f.totalDegree * l ^ r := by exact_mod_cast h1
    have h3 : f.totalDegree * l ^ r ≤ 2 * l ^ r := Nat.mul_le_mul_right _ hdeg
    have h4 : l ^ r = l ^ (r - 1) * l := by rw [← pow_succ]; congr 1; omega
    exact Nat.le_of_mul_le_mul_right (h2.trans (h3.trans (by rw [h4, ← mul_assoc]))) hl.pos
  have htc : t.card ≤ 3 * l ^ (r - 1) := by
    have h1 := Finset.card_union_le (Z.filter fun v => v ≠ 0) (line e)
    have h2 := Finset.card_filter_le Z (fun v => v ≠ 0)
    rw [hline e he] at h1
    have h3 : l ≤ l ^ (r - 1) := Nat.le_self_pow (by omega) l
    change t.card ≤ _ at h1
    omega
  have hcov := UD.cover t (fun w => {p : ℕ | l ∣ p - 1 ∧ (∀ i, ¬ p ∣ q i) ∧ ∃ u : ZMod l, Lg q l p (u • w)})
    (fun _ => 1 / ((l - 1 : ℕ) * (l : ℝ) ^ (r - 1))) (fun w hw => UD_line q hq hinj l hl w (ht0 w hw))
    (l - 1) (by omega) {p : ℕ | l ∣ p - 1 ∧ (∀ i, ¬ p ∣ q i) ∧ ∃ v, Lg q l p v ∧ MvPolynomial.eval v f = 0} (by
      rintro p hp ⟨h1, h2, v, hv, hfv⟩
      by_cases hv0 : v = 0
      · refine ⟨line e, Finset.subset_union_right, (hline e he).ge, fun w _ => ⟨h1, h2, 0, ?_⟩⟩
        rw [zero_smul, ← hv0]; exact hv
      · refine ⟨line v, ?_, (hline v hv0).ge, ?_⟩
        · intro w hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhom u v hfv⟩, ?_⟩)
          exact smul_ne_zero (Finset.mem_filter.mp hu).2 hv0
        · intro w hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          refine ⟨h1, h2, u⁻¹, ?_⟩
          rw [smul_smul, inv_mul_cancel₀ (Finset.mem_filter.mp hu).2, one_smul]
          exact hv)
  refine hcov.weaken ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    linarith
  have hlp : (0 : ℝ) < (l : ℝ) ^ (r - 1) := by have := hl.pos; positivity
  rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (t.card : ℝ) ≤ 3 * (l : ℝ) ^ (r - 1) := by exact_mod_cast htc
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ((l : ℝ) - 1))]

lemma totient_prod (L : Finset ℕ) (hL : ∀ l ∈ L, l.Prime) : (∏ l ∈ L, l).totient = ∏ l ∈ L, (l - 1) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul, ih fun l hl => hL l (Finset.mem_insert_of_mem hl),
      Nat.totient_prime (hL a (Finset.mem_insert_self _ _))]
    refine Nat.Coprime.prod_right fun i hi => ?_
    exact (Nat.coprime_primes (hL a (Finset.mem_insert_self _ _)) (hL i (Finset.mem_insert_of_mem hi))).mpr (fun h => ha (h ▸ hi))

lemma UD_ap (L : Finset ℕ) (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l) :
    UD {p : ℕ | ∀ l ∈ L, ¬ l ∣ p - 1} (∏ l ∈ L, (1 - 1 / ((l : ℝ) - 1))) := by
  classical
  set M := ∏ l ∈ L, l with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl => (hL l hl).1.ne_zero
  have : NeZero M := ⟨hM0⟩
  let Good : Finset (ZMod M) := Finset.univ.filter fun a => IsUnit a ∧ ∀ l ∈ L, ¬ l ∣ a.val ∧ ¬ (a.val ≡ 1 [MOD l])
  have hu : UD {n : ℕ | ∃ a ∈ Good, (n : ZMod M) = a} (∑ a ∈ Good, (M.totient : ℝ)⁻¹) :=
    UD.biUnion Good (fun a => {n : ℕ | (n : ZMod M) = a}) _ fun a ha => UD_residue M a (Finset.mem_filter.mp ha).2.1
  have h2 := (hu.union (UD.finite M)).mono (S := {p : ℕ | ∀ l ∈ L, ¬ l ∣ p - 1}) (by
    intro p hp hpL
    by_cases hpM : p ∣ M
    · exact Or.inr ⟨hpM, hM0⟩
    · left
      refine ⟨(p : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun l hl => ?_⟩, rfl⟩
      · rw [ZMod.isUnit_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpM
      · have hlM : l ∣ M := Finset.dvd_prod_of_mem _ hl
        have hmod : (p : ZMod M).val ≡ p [MOD l] := by
          rw [ZMod.val_natCast]
          exact (Nat.mod_modEq p M).of_dvd hlM
        constructor
        · intro hd
          have h3 : l ∣ p := (hmod.dvd_iff dvd_rfl).mp hd
          have h4 := (Nat.prime_dvd_prime_iff_eq (hL l hl).1 hp).mp h3
          exact hpM (h4 ▸ hlM)
        · intro h
          exact hpL l hl ((Nat.modEq_iff_dvd' hp.one_le).mp (hmod.symm.trans h).symm))
  refine h2.weaken ?_
  have htot : M.totient = ∏ l ∈ L, (l - 1) := totient_prod L fun l hl => (hL l hl).1
  rw [add_zero, Finset.sum_const, nsmul_eq_mul, htot]
  have hcard : Good.card ≤ ∏ l ∈ L, (l - 2) := by
    have h1 : Good.card ≤ (Finset.pi L fun l => (Finset.range l).filter fun x => x ≠ 0 ∧ x ≠ 1).card := by
      refine Finset.card_le_card_of_injOn (fun a => fun l _ => a.val % l) ?_ ?_
      · intro a ha
        have ha' := (Finset.mem_filter.mp ha).2.2
        refine Finset.mem_coe.mpr (Finset.mem_pi.mpr fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (hL l hl).1.pos), ?_, ?_⟩)
        · exact fun h => (ha' l hl).1 (Nat.dvd_of_mod_eq_zero h)
        · intro h
          refine (ha' l hl).2 ?_
          have h' : a.val % l = 1 := h
          rw [Nat.ModEq, h', Nat.mod_eq_of_lt (hL l hl).1.one_lt]
      · intro a _ b _ hab
        have h3 : ∀ l ∈ L, a.val ≡ b.val [MOD l] := fun l hl => congrFun (congrFun hab l) hl
        have h4 : (M : ℤ) ∣ (b.val : ℤ) - a.val := by
          have hMc : (M : ℤ) = ∏ l ∈ L, (l : ℤ) := by rw [hM, Nat.cast_prod]
          rw [hMc]
          refine Finset.prod_dvd_of_coprime ?_ fun l hl => (Nat.modEq_iff_dvd.mp (h3 l hl))
          intro x hx y hy hxy
          exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hL x hx).1 (hL y hy).1).mpr hxy)
        have h5 := Nat.modEq_iff_dvd.mpr h4
        exact ZMod.val_injective M (h5.eq_of_lt_of_lt (ZMod.val_lt a) (ZMod.val_lt b))
    refine h1.trans ?_
    rw [Finset.card_pi]
    refine Finset.prod_le_prod' fun l hl => ?_
    have h6 : (Finset.range l).filter (fun x => x ≠ 0 ∧ x ≠ 1) ⊆ Finset.Ico 2 l := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_Ico]; omega
    simpa using Finset.card_le_card h6
  have h7 : (Good.card : ℝ) ≤ ∏ l ∈ L, ((l : ℝ) - 2) := by
    have : (Good.card : ℝ) ≤ ((∏ l ∈ L, (l - 2) : ℕ) : ℝ) := by exact_mod_cast hcard
    refine this.trans (le_of_eq ?_)
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun l hl => by rw [Nat.cast_sub (by have := (hL l hl).2; omega)]; norm_num
  have h8 : ((∏ l ∈ L, (l - 1) : ℕ) : ℝ) = ∏ l ∈ L, ((l : ℝ) - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun l hl => by rw [Nat.cast_sub (by have := (hL l hl).2; omega)]; norm_num
  have hpos : ∀ l ∈ L, (0 : ℝ) < (l : ℝ) - 1 := fun l hl => by
    have : (3 : ℝ) ≤ l := by exact_mod_cast (hL l hl).2
    linarith
  rw [h8, ← div_eq_mul_inv, div_le_iff₀ (Finset.prod_pos hpos), ← Finset.prod_mul_distrib]
  refine h7.trans (le_of_eq (Finset.prod_congr rfl fun l hl => ?_))
  have := hpos l hl
  field_simp
  ring

open scoped Classical in
lemma density_contra (S : Set ℕ) (d : ℝ) (hd : 0 < d)
    (h : Tendsto (fun N : ℕ => ((((Finset.range (N + 3)).filter (fun p => p.Prime ∧ p ∈ S)).card : ℝ) /
          (Nat.primeCounting (N + 2) : ℝ))) atTop (𝓝 d))
    (l1 : ℕ) (hB : ∀ l, l.Prime → l1 < l → UD {p | p ∈ S ∧ l ∣ p - 1} (3 / ((l : ℝ) - 1) ^ 2)) : False := by
  -- choose the set of primes
  have hsum : Summable (fun n : ℕ => 12 / (n : ℝ) ^ 2) := by
    have := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [div_eq_mul_inv] using this.mul_left 12
  obtain ⟨s0, hs0⟩ := summable_iff_vanishing_norm.mp hsum (d / 8) (by positivity)
  let l2 := l1 + s0.sup id + 3
  have hns : ¬ Summable (Set.indicator {n : ℕ | n.Prime ∧ l2 < n} (fun n : ℕ => (1 : ℝ) / n)) := by
    intro hs
    apply not_summable_one_div_on_primes
    rw [← summable_nat_add_iff (l2 + 1)] at hs ⊢
    refine hs.congr fun n => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    have : l2 < n + (l2 + 1) := by omega
    simp [this]
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, Real.log (8 / d) ≤ ∑ n ∈ F, Set.indicator {n : ℕ | n.Prime ∧ l2 < n} (fun n : ℕ => (1 : ℝ) / n) n := by
    by_contra hcon
    push Not at hcon
    exact hns (summable_of_sum_le (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) fun F => (hcon F).le)
  let L := F.filter fun n => n.Prime ∧ l2 < n
  have hLm : ∀ l ∈ L, l.Prime ∧ l2 < l := fun l hl => (Finset.mem_filter.mp hl).2
  have hFL : Real.log (8 / d) ≤ ∑ l ∈ L, (1 : ℝ) / l := by
    refine hF.trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by rw [Set.indicator_apply]; rfl
  have hprod : ∏ l ∈ L, (1 - 1 / ((l : ℝ) - 1)) ≤ d / 8 := by
    have hpos : ∀ l ∈ L, (3 : ℝ) < l := fun l hl => by
      have := (hLm l hl).2
      exact_mod_cast (by omega : 3 < l)
    calc ∏ l ∈ L, (1 - 1 / ((l : ℝ) - 1)) ≤ ∏ l ∈ L, Real.exp (-(1 / (l : ℝ))) := by
          refine Finset.prod_le_prod (fun l hl => ?_) (fun l hl => ?_)
          · have := hpos l hl
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · have := hpos l hl
            have h1 := Real.add_one_le_exp (-(1 / (l : ℝ)))
            have h2 : 1 / (l : ℝ) ≤ 1 / ((l : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
            linarith
      _ = Real.exp (-∑ l ∈ L, 1 / (l : ℝ)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-Real.log (8 / d)) := Real.exp_le_exp.mpr (by linarith)
      _ = d / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsq : ∑ l ∈ L, 3 / ((l : ℝ) - 1) ^ 2 ≤ d / 8 := by
    have h1 := hs0 L (by
      rw [Finset.disjoint_left]
      intro l hl hl0
      have h2 := (hLm l hl).2
      have h3 : l ≤ s0.sup id := Finset.le_sup (f := id) hl0
      omega)
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) ((le_abs_self _).trans h1.le)
    have : (3 : ℝ) < l := by
      have := (hLm l hl).2
      exact_mod_cast (by omega : 3 < l)
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  have hUD : UD S (d / 4) := by
    have h1 := UD_ap L fun l hl => ⟨(hLm l hl).1, by have := (hLm l hl).2; omega⟩
    have h2 := UD.biUnion L (fun l => {p | p ∈ S ∧ l ∣ p - 1}) (fun l => 3 / ((l : ℝ) - 1) ^ 2)
      fun l hl => hB l (hLm l hl).1 (by have := (hLm l hl).2; omega)
    refine ((h1.union h2).mono ?_).weaken (by linarith)
    intro p _ hpS
    by_cases hp : ∃ l ∈ L, l ∣ p - 1
    · obtain ⟨l, hl, hd⟩ := hp
      exact Or.inr ⟨l, hl, hpS, hd⟩
    · left
      intro l hl hd
      exact hp ⟨l, hl, hd⟩
  obtain ⟨C1, hC1⟩ := hUD
  obtain ⟨C2, hC2⟩ := E_lower
  obtain ⟨C3, hC3⟩ := nat_density S d hd h
  have hlim : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [ev12] with s hs
        simp only [Set.mem_Ioi]; linarith [hs.1]
    have h2 := tendsto_inv_nhdsGT_zero.comp h1
    exact h2.congr fun s => by simp [one_div]
  have hev := hlim.eventually (eventually_gt_atTop ((C1 + C3 + d / 2 * C2) / (d / 4)))
  obtain ⟨s, h1, h2, h3, h4⟩ := (hC1.and (hC2.and (hev.and ev12))).exists
  have h5 := hC3 s h4.1
  rw [div_lt_iff₀ (by positivity)] at h3
  nlinarith

end OMA.Aux86237
namespace OMA.Aux86237
open OMA.S_mo_86237

lemma factor (Qs : Finset ℕ) (n : ℕ) (hn : n ≠ 0) (h : n.primeFactors ⊆ Qs) :
    n = ∏ p ∈ Qs, p ^ n.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  refine Finsupp.prod_of_support_subset _ (by simpa using h) _ (by simp)

/-- exponent data for a rational number -/
def Fac {r : ℕ} (q : Fin r → ℕ) (x : ℚ) (ε : ℤˣ) (f g : Fin r → ℕ) : Prop :=
  x.num = ε * ∏ i, (q i : ℤ) ^ f i ∧ (x.den : ℤ) = ∏ i, (q i : ℤ) ^ g i

lemma exists_primes (xs : Finset ℚ) (hxs : ∀ x ∈ xs, x ≠ 0) :
    ∃ (r : ℕ) (q : Fin r → ℕ), 2 ≤ r ∧ (∀ i, (q i).Prime) ∧ Function.Injective q ∧
      ∀ x ∈ xs, ∃ ε f g, Fac q x ε f g := by
  classical
  let N : ℕ := 6 * ∏ x ∈ xs, (x.num.natAbs * x.den)
  have hN : N ≠ 0 := by
    refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun x hx => mul_ne_zero ?_ x.den_nz)
    simpa using hxs x hx
  let Qs := N.primeFactors
  let e := Qs.equivFin
  have hQ : ∀ p ∈ Qs, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine ⟨Qs.card, fun i => (e.symm i : ℕ), ?_, fun i => hQ _ (e.symm i).2, ?_, ?_⟩
  · have h1 : ({2, 3} : Finset ℕ) ⊆ Qs := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      refine Nat.mem_primeFactors.mpr ?_
      rcases hp with rfl | rfl
      · exact ⟨Nat.prime_two, Dvd.dvd.mul_right (by norm_num) _, hN⟩
      · exact ⟨Nat.prime_three, Dvd.dvd.mul_right (by norm_num) _, hN⟩
    simpa using Finset.card_le_card h1
  · exact Subtype.val_injective.comp e.symm.injective
  · intro x hx
    have hre : ∀ n : ℕ, n ≠ 0 → n.primeFactors ⊆ Qs → (n : ℤ) = ∏ i : Fin Qs.card, ((e.symm i : ℕ) : ℤ) ^ n.factorization (e.symm i) := by
      intro n hn h
      conv_lhs => rw [factor Qs n hn h]
      push_cast
      rw [← Finset.prod_coe_sort, ← Equiv.prod_comp e.symm]
    have hd : x.num.natAbs * x.den ∣ N := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun x : ℚ => x.num.natAbs * x.den) hx) _
    have hnum : x.num.natAbs ≠ 0 := by simpa using hxs x hx
    have h1 := hre x.num.natAbs hnum (Nat.primeFactors_mono ((Dvd.intro _ rfl).trans hd) hN)
    have h2 := hre x.den x.den_nz (Nat.primeFactors_mono ((Dvd.intro_left _ rfl).trans hd) hN)
    rcases Int.natAbs_eq x.num with h | h
    · refine ⟨1, fun i => x.num.natAbs.factorization (e.symm i), fun i => x.den.factorization (e.symm i), ?_, h2⟩
      rw [← h1, ← h]; simp
    · refine ⟨-1, fun i => x.num.natAbs.factorization (e.symm i), fun i => x.den.factorization (e.symm i), ?_, h2⟩
      rw [← h1]; rw [Units.val_neg, Units.val_one, neg_one_mul]; exact h

def lin {r : ℕ} (α : Fin r → ℤ) (x : Fin r → ℤ) : ℤ := ∑ i, α i * x i

lemma lin_comb {r : ℕ} (α : Fin r → ℤ) (u v : ℤ) (x y : Fin r → ℤ) :
    lin α (u • x + v • y) = u * lin α x + v * lin α y := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lin_coef {r : ℕ} (α β : Fin r → ℤ) (u v : ℤ) (x : Fin r → ℤ) :
    lin (fun i => u * α i - v * β i) x = u * lin α x - v * lin β x := by
  simp only [lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lin_single {r : ℕ} (α : Fin r → ℤ) (i : Fin r) : lin α (Pi.single i 1) = α i := by
  simp [lin, Pi.single_apply]

lemma lin_zero {r : ℕ} (α : Fin r → ℤ) (h : ∀ x, lin α x = 0) : α = 0 := by
  funext i; rw [← lin_single α i, h]; rfl

lemma lin_prod {r : ℕ} (α β : Fin r → ℤ) (h : ∀ x, lin α x * lin β x = 0) : α = 0 ∨ β = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x, lin α x ≠ 0 := by
    by_contra h'; push Not at h'; exact hcon.1 (lin_zero α h')
  obtain ⟨y, hy⟩ : ∃ x, lin β x ≠ 0 := by
    by_contra h'; push Not at h'; exact hcon.2 (lin_zero β h')
  have hx' : lin β x = 0 := (mul_eq_zero.mp (h x)).resolve_left hx
  have hy' : lin α y = 0 := (mul_eq_zero.mp (h y)).resolve_right hy
  have := h ((1 : ℤ) • x + (1 : ℤ) • y)
  rw [lin_comb, lin_comb, hx', hy'] at this
  simp at this
  tauto

/-- proportional rows or columns -/
lemma det_zero {r : ℕ} (α β γ δ : Fin r → ℤ) (h : ∀ x, lin α x * lin δ x - lin β x * lin γ x = 0) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ((∀ i, m * β i = n * α i ∧ m * δ i = n * γ i) ∨
      (∀ i, m * γ i = n * α i ∧ m * δ i = n * β i)) := by
  by_cases hα : α = 0
  · subst hα
    have h1 : ∀ x, lin β x * lin γ x = 0 := fun x => by
      have := h x
      simpa [lin] using this
    rcases lin_prod β γ h1 with rfl | rfl
    · exact ⟨0, 1, Or.inr one_ne_zero, Or.inr fun i => by simp⟩
    · exact ⟨0, 1, Or.inr one_ne_zero, Or.inl fun i => by simp⟩
  · obtain ⟨x0, hx0⟩ : ∃ x, lin α x ≠ 0 := by
      by_contra h'; push Not at h'; exact hα (lin_zero α h')
    have h1 : ∀ x, lin (fun i => lin α x0 * β i - lin β x0 * α i) x * lin (fun i => lin α x0 * γ i - lin γ x0 * α i) x = 0 := by
      intro x
      have := h (lin α x0 • x + (-lin α x) • x0)
      simp only [lin_comb] at this
      rw [lin_coef, lin_coef]
      linear_combination -this
    have fin : ∀ β γ : Fin r → ℤ, (∀ x, lin α x * lin δ x - lin β x * lin γ x = 0) →
        (fun i => lin α x0 * β i - lin β x0 * α i) = 0 →
        ∀ i, lin α x0 * β i = lin β x0 * α i ∧ lin α x0 * δ i = lin β x0 * γ i := by
      intro β γ h hb
      have h2 : ∀ x, lin α x0 * lin β x = lin β x0 * lin α x := fun x => by
        have : lin (fun i => lin α x0 * β i - lin β x0 * α i) x = 0 := by rw [hb]; simp [lin]
        rw [lin_coef] at this
        linarith
      have h3 : ∀ x, lin α x * lin (fun i => lin α x0 * δ i - lin β x0 * γ i) x = 0 := fun x => by
        rw [lin_coef]
        linear_combination lin α x0 * h x + lin γ x * h2 x
      have h4 := (lin_prod _ _ h3).resolve_left hα
      intro i
      have e1 := congrFun hb i
      have e2 := congrFun h4 i
      simp only [Pi.zero_apply] at e1 e2
      exact ⟨by linarith, by linarith⟩
    rcases lin_prod _ _ h1 with hb | hb
    · exact ⟨lin α x0, lin β x0, Or.inl hx0, Or.inl (fin β γ h hb)⟩
    · exact ⟨lin α x0, lin γ x0, Or.inl hx0, Or.inr (fin γ β (fun x => by rw [mul_comm (lin γ x)]; exact h x) hb)⟩

lemma fac_val {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, (q i).Prime) (x : ℚ) (ε : ℤˣ) (f g : Fin r → ℕ) (h : Fac q x ε f g) :
    x = ((ε : ℤ) : ℚ) * ∏ i, (q i : ℚ) ^ ((f i : ℤ) - g i) := by
  have hq0 : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne_zero
  rw [← Rat.num_div_den x]
  have h1 : (x.num : ℚ) = ((ε : ℤ) : ℚ) * ∏ i, (q i : ℚ) ^ f i := by rw [h.1]; push_cast; rfl
  have h2 : (x.den : ℚ) = ∏ i, (q i : ℚ) ^ g i := by
    have := congrArg (Int.cast : ℤ → ℚ) h.2
    push_cast at this
    exact this
  rw [h1, h2, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (hq0 i), zpow_natCast, zpow_natCast]

/-- proportional exponents give a multiplicative relation -/
lemma fac_rel {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, (q i).Prime) (x y : ℚˣ) (ε ε' : ℤˣ) (f g f' g' : Fin r → ℕ)
    (h : Fac q x.val ε f g) (h' : Fac q y.val ε' f' g') (m n : ℤ)
    (hmn : ∀ i, m * ((f' i : ℤ) - g' i) = n * ((f i : ℤ) - g i)) : x ^ (-(2 * n)) * y ^ (2 * m) = 1 := by
  have h1 := fac_val q hq _ _ _ _ h
  have h2 := fac_val q hq _ _ _ _ h'
  have hq0 : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne_zero
  have hsq : ∀ (x : ℚ) (ε : ℤˣ) (v : Fin r → ℤ) (k : ℤ), x = ((ε : ℤ) : ℚ) * ∏ i, (q i : ℚ) ^ v i →
      x ^ (2 * k) = ∏ i, (q i : ℚ) ^ (2 * (k * v i)) := by
    intro x ε v k hx
    rw [hx, mul_zpow, zpow_mul]
    have : (((ε : ℤ) : ℚ)) ^ (2 : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    rw [this, one_zpow, one_mul, ← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul]; congr 1; ring
  apply Units.ext
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_one, zpow_neg,
    hsq _ _ _ n h1, hsq _ _ _ m h2]
  simp only [hmn]
  refine inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hq0 i))

lemma exists_H (Γ : Subgroup (TorusPoints ℚ)) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (h : ∀ x ∈ Γ, x.1 ^ m * x.2 ^ n = 1) :
    ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
            H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧
              ∀ x : Γ, geometricPoint x.val ∈ H := by
  let H : Subgroup (TorusPoints (AlgebraicClosure ℚ)) :=
    { carrier := {z | z.1 ^ m * z.2 ^ n = 1}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_zpow, mul_mul_mul_comm, ha, hb, one_mul]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [Prod.fst_inv, Prod.snd_inv, inv_zpow, inv_zpow, ← mul_inv, ha, inv_one] }
  have hmem : ∀ z, z ∈ H ↔ z.1 ^ m * z.2 ^ n = 1 := fun z => Iff.rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro htop
    let t : (AlgebraicClosure ℚ)ˣ := Units.mk0 2 two_ne_zero
    have ht : ∀ k : ℤ, t ^ k = 1 → k = 0 := by
      intro k hk
      have h1 := congrArg Units.val hk
      rw [Units.val_zpow_eq_zpow_val, Units.val_one] at h1
      have h2 : ((2 : ℚ) ^ k) = 1 := by
        apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
        rw [map_zpow₀, map_one, map_ofNat]
        exact h1
      exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2
    rcases hmn with h0 | h0
    · have : ((t, 1) : TorusPoints (AlgebraicClosure ℚ)) ∈ H := by rw [htop]; trivial
      rw [hmem] at this
      simp only [one_zpow, mul_one] at this
      exact h0 (ht m this)
    · have : ((1, t) : TorusPoints (AlgebraicClosure ℚ)) ∈ H := by rw [htop]; trivial
      rw [hmem] at this
      simp only [one_zpow, one_mul] at this
      exact h0 (ht n this)
  · refine ⟨Ideal.span {MvPolynomial.X 0 ^ m.toNat * MvPolynomial.X 1 ^ n.toNat -
      MvPolynomial.X 0 ^ (-m).toNat * MvPolynomial.X 1 ^ (-n).toNat}, fun z => ?_⟩
    rw [hmem, MvPolynomial.mem_zeroLocus_iff]
    have key : z.1 ^ m * z.2 ^ n = 1 ↔ z.1 ^ m.toNat * z.2 ^ n.toNat = z.1 ^ (-m).toNat * z.2 ^ (-n).toNat := by
      have e1 : ∀ (u : (AlgebraicClosure ℚ)ˣ) (k : ℤ), u ^ k = u ^ k.toNat * (u ^ (-k).toNat)⁻¹ := by
        intro u k
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        congr 1; omega
      rw [e1 z.1 m, e1 z.2 n, mul_mul_mul_comm, ← mul_inv, mul_inv_eq_one]
    rw [key]
    constructor
    · intro h1 p hp
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul]
      have h2 := congrArg Units.val h1
      simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h2
      simp [h2]
    · intro h1
      have h2 := h1 _ (Ideal.mem_span_singleton_self _)
      apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      simpa [sub_eq_zero] using h2
  · intro x
    rw [hmem]
    simp only [geometricPoint]
    rw [← map_zpow, ← map_zpow, ← map_mul, h x.1 x.2, map_one]

/-- discrete logarithm modulo `l` -/
lemma exists_chi (p l : ℕ) [Fact p.Prime] (hl : l ∣ p - 1) :
    ∃ χ : (ZMod p)ˣ →* Multiplicative (ZMod l), ∀ x, χ x = 1 → x ^ ((p - 1) / l) = 1 := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  let e : Multiplicative (ZMod (Nat.card (ZMod p)ˣ)) ≃* (ZMod p)ˣ := zmodCyclicMulEquiv inferInstance
  have hl' : l ∣ Nat.card (ZMod p)ˣ := by rw [hcard]; exact hl
  let c : ZMod (Nat.card (ZMod p)ˣ) →+ ZMod l := (ZMod.castHom hl' (ZMod l)).toAddMonoidHom
  refine ⟨(AddMonoidHom.toMultiplicative c).comp e.symm.toMonoidHom, fun x hx => ?_⟩
  have hx' : ZMod.castHom hl' (ZMod l) (Multiplicative.toAdd (e.symm x)) = 0 := hx
  set y := Multiplicative.toAdd (e.symm x) with hy
  have hN : NeZero (Nat.card (ZMod p)ˣ) := ⟨Nat.card_pos.ne'⟩
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hx'
  obtain ⟨k, hk⟩ := hx'
  have h1 : ((p - 1) / l) • y = 0 := by
    rw [← ZMod.natCast_zmod_val y, hk, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, Nat.div_mul_cancel hl, Nat.cast_mul, ← hcard, ZMod.natCast_self, zero_mul]
  have h2 : (e.symm x) ^ ((p - 1) / l) = 1 := h1
  rw [← map_pow] at h2
  exact (map_eq_one_iff e.symm e.symm.injective).mp h2

lemma chi_val {r p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hl2 : l ≠ 2) (q : Fin r → ℕ) (qb : Fin r → (ZMod p)ˣ)
    (hqb : ∀ i, (qb i : ZMod p) = q i) (χ : (ZMod p)ˣ →* Multiplicative (ZMod l))
    (x : ℚ) (ε : ℤˣ) (f g : Fin r → ℕ) (h : Fac q x ε f g) (z : (ZMod p)ˣ) (hz : ReducesCoordinateTo p x z.val) :
    (χ z).toAdd = ∑ i, (((f i : ℤ) - g i : ℤ) : ZMod l) * (χ (qb i)).toAdd := by
  have : Fact l.Prime := ⟨hl⟩
  let η : (ZMod p)ˣ := Units.map (Int.castRingHom (ZMod p)).toMonoidHom ε
  have hη : (χ η).toAdd = 0 := by
    have h1 : η * η = 1 := by
      simp only [η]
      rw [← map_mul, Int.units_mul_self, map_one]
    have h2 := congrArg (fun t => (χ t).toAdd) h1
    simp only [map_mul, map_one, toAdd_mul, toAdd_one] at h2
    rw [← two_mul] at h2
    refine (mul_eq_zero.mp h2).resolve_left ?_
    intro h3
    have h4 : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h3
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h4)
  have key : z * ∏ i, qb i ^ g i = η * ∏ i, qb i ^ f i := by
    apply Units.ext
    have h1 := hz.2
    have h2 : ((x.den : ℤ) : ZMod p) = ∏ i, (q i : ZMod p) ^ g i := by rw [h.2]; push_cast; rfl
    have h3 : ((x.num : ℤ) : ZMod p) = ((ε : ℤ) : ZMod p) * ∏ i, (q i : ZMod p) ^ f i := by rw [h.1]; push_cast; rfl
    rw [h3, ← Int.cast_natCast, h2] at h1
    simp only [Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, hqb]
    exact h1
  have h5 := congrArg (fun t => (χ t).toAdd) key
  simp only [map_mul, map_prod, map_pow, toAdd_mul, toAdd_prod, toAdd_pow, hη, zero_add, nsmul_eq_mul] at h5
  have h6 : ∑ i, (((f i : ℤ) - g i : ℤ) : ZMod l) * (χ (qb i)).toAdd = ∑ i, (f i : ZMod l) * (χ (qb i)).toAdd - ∑ i, (g i : ZMod l) * (χ (qb i)).toAdd := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [h6, ← h5]; ring

noncomputable def lp {r : ℕ} (l : ℕ) (α : Fin r → ℤ) : MvPolynomial (Fin r) (ZMod l) :=
  ∑ i, MvPolynomial.C (α i : ZMod l) * MvPolynomial.X i

lemma lp_eval {r l : ℕ} (α : Fin r → ℤ) (v : Fin r → ZMod l) : MvPolynomial.eval v (lp l α) = ∑ i, (α i : ZMod l) * v i := by
  simp [lp]

lemma lp_deg {r l : ℕ} (hl : l.Prime) (α : Fin r → ℤ) : (lp l α).totalDegree ≤ 1 := by
  have : Fact l.Prime := ⟨hl⟩
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma mainlemma (Γ : Subgroup (TorusPoints ℚ)) (e : Multiplicative (ℤ × ℤ) ≃* Γ)
    (hden : HasPositivePrimeDensity (cyclicReductionPrimes Γ)) :
    ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
            H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧ ∀ x : Γ, geometricPoint x.val ∈ H := by
  classical
  let g1 : Γ := e (Multiplicative.ofAdd (1, 0))
  let g2 : Γ := e (Multiplicative.ofAdd (0, 1))
  have hexp : ∀ i j : ℤ, e (Multiplicative.ofAdd (i, j)) = g1 ^ i * g2 ^ j := by
    intro i j
    simp only [g1, g2]
    have h1 : Multiplicative.ofAdd ((i, j) : ℤ × ℤ) = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ i * Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ j := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_mul, toAdd_zpow]
    rw [h1, map_mul, map_zpow, map_zpow]
  have hind : ∀ i j : ℤ, g1 ^ i * g2 ^ j = 1 → i = 0 ∧ j = 0 := by
    intro i j h
    rw [← hexp, ← map_one e] at h
    have := congrArg Multiplicative.toAdd (e.injective h)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hgen : ∀ x : Γ, ∃ i j : ℤ, x = g1 ^ i * g2 ^ j := by
    intro x
    refine ⟨(Multiplicative.toAdd (e.symm x)).1, (Multiplicative.toAdd (e.symm x)).2, ?_⟩
    rw [← hexp]
    exact (e.apply_symm_apply x).symm
  set a := g1.val.1 with ha
  set b := g1.val.2 with hb
  set c := g2.val.1 with hc
  set d := g2.val.2 with hd
  obtain ⟨r, q, hr, hq, hinj, hfac⟩ := exists_primes {a.val, b.val, c.val, d.val} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Units.ne_zero _)
  obtain ⟨εa, fa, ga, hfa⟩ := hfac a.val (by simp)
  obtain ⟨εb, fb, gb, hfb⟩ := hfac b.val (by simp)
  obtain ⟨εc, fc, gc, hfc⟩ := hfac c.val (by simp)
  obtain ⟨εd, fd, gd, hfd⟩ := hfac d.val (by simp)
  set α : Fin r → ℤ := fun i => (fa i : ℤ) - ga i with hα
  set β : Fin r → ℤ := fun i => (fb i : ℤ) - gb i with hβ
  set γ : Fin r → ℤ := fun i => (fc i : ℤ) - gc i with hγ
  set δ : Fin r → ℤ := fun i => (fd i : ℤ) - gd i with hδ
  by_cases hdet : ∀ x, lin α x * lin δ x - lin β x * lin γ x = 0
  · obtain ⟨m, n, hmn, h | h⟩ := det_zero α β γ δ hdet
    · refine exists_H Γ (-(2 * n)) (2 * m) (by rcases hmn with h | h; right; omega; left; omega) ?_
      have h1 := fac_rel q hq a b _ _ _ _ _ _ hfa hfb m n (fun i => (h i).1)
      have h2 := fac_rel q hq c d _ _ _ _ _ _ hfc hfd m n (fun i => (h i).2)
      let φ : TorusPoints ℚ →* ℚˣ :=
        { toFun := fun x => x.1 ^ (-(2 * n)) * x.2 ^ (2 * m)
          map_one' := by simp
          map_mul' := fun x y => by rw [Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_zpow, mul_mul_mul_comm] }
      intro x hx
      obtain ⟨i, j, hij⟩ := hgen ⟨x, hx⟩
      have hx2 : x = g1.val ^ i * g2.val ^ j := congrArg Subtype.val hij
      change φ x = 1
      rw [hx2, map_mul, map_zpow, map_zpow, show φ g1.val = 1 from h1, show φ g2.val = 1 from h2]
      simp
    · exfalso
      have h1 := fac_rel q hq a c _ _ _ _ _ _ hfa hfc m n (fun i => (h i).1)
      have h2 := fac_rel q hq b d _ _ _ _ _ _ hfb hfd m n (fun i => (h i).2)
      have h3 : g1 ^ (-(2 * n)) * g2 ^ (2 * m) = 1 := by
        apply Subtype.ext
        exact Prod.ext h1 h2
      have := hind _ _ h3
      omega
  · exfalso
    push Not at hdet
    obtain ⟨x0, hx0⟩ := hdet
    obtain ⟨dd, hdd, hlim⟩ := hden
    refine density_contra (cyclicReductionPrimes Γ) dd hdd ?_ ((lin α x0 * lin δ x0 - lin β x0 * lin γ x0).natAbs + 2) ?_
    · convert hlim
    intro l hl hlbig
    have : Fact l.Prime := ⟨hl⟩
    let f : MvPolynomial (Fin r) (ZMod l) := lp l α * lp l δ - lp l β * lp l γ
    have hfev : ∀ v, MvPolynomial.eval v f = (∑ i, (α i : ZMod l) * v i) * (∑ i, (δ i : ZMod l) * v i) -
        (∑ i, (β i : ZMod l) * v i) * (∑ i, (γ i : ZMod l) * v i) := by
      intro v
      simp only [f, map_sub, map_mul, lp_eval]
    have hf0 : f ≠ 0 := by
      intro h0
      have h1 := hfev (fun i => (x0 i : ZMod l))
      rw [h0, map_zero] at h1
      have h2 : ((lin α x0 * lin δ x0 - lin β x0 * lin γ x0 : ℤ) : ZMod l) = 0 := by
        rw [h1]; simp only [lin]; push_cast; rfl
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      have h3 := Int.natAbs_dvd_natAbs.mpr h2
      have h4 := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) h3
      simp only [Int.natAbs_natCast] at h4
      omega
    have hfd2 : f.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (lp_deg hl α) (lp_deg hl δ))
      · exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (lp_deg hl β) (lp_deg hl γ))
    have hhom : ∀ (u : ZMod l) (v : Fin r → ZMod l), MvPolynomial.eval v f = 0 → MvPolynomial.eval (u • v) f = 0 := by
      intro u v h0
      rw [hfev] at h0 ⊢
      have : ∀ κ : Fin r → ℤ, ∑ i, (κ i : ZMod l) * (u • v) i = u * ∑ i, (κ i : ZMod l) * v i := by
        intro κ
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, this, this, this]
      linear_combination u ^ 2 * h0
    have hquad := UD_quadric hr q hq hinj l hl f hf0 hfd2 hhom
    have hfin := UD.finite (∏ i, q i)
    refine ((hquad.union hfin).mono ?_).weaken (by rw [add_zero])
    rintro p hp ⟨⟨-, hred, hcyc⟩, hlp⟩
    by_cases hpq : ∃ i, p ∣ q i
    · obtain ⟨i, hi⟩ := hpq
      exact Or.inr ⟨hi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), Finset.prod_ne_zero_iff.mpr fun i _ => (hq i).ne_zero⟩
    push Not at hpq
    refine Or.inl ⟨hlp, hpq, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨χ, hχ⟩ := exists_chi p l hlp
    have hqb : ∀ i, (q i : ZMod p) ≠ 0 := fun i h0 => hpq i ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    let qb : Fin r → (ZMod p)ˣ := fun i => Units.mk0 (q i : ZMod p) (hqb i)
    refine ⟨fun i => (χ (qb i)).toAdd, ?_, ?_⟩
    · intro t ht
      have h1 : χ (∏ i, qb i ^ t i) = 1 := by
        apply Multiplicative.toAdd.injective
        simp only [map_prod, map_pow, toAdd_prod, toAdd_pow, nsmul_eq_mul, toAdd_one]
        exact ht
      have h2 := congrArg Units.val (hχ _ h1)
      simp only [Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_one, qb, Units.val_mk0] at h2
      have h3 : 1 ≤ (∏ i, q i ^ t i) ^ ((p - 1) / l) :=
        Nat.one_le_pow _ _ (Finset.prod_pos fun i _ => pow_pos (hq i).pos _)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h3]
      push_cast
      rw [h2, sub_self]
    · obtain ⟨y1, hy1⟩ := hred g1
      obtain ⟨y2, hy2⟩ := hred g2
      have hl2 : l ≠ 2 := by omega
      have e1 := chi_val hl hl2 q qb (fun i => rfl) χ a.val _ _ _ hfa y1.1 hy1.1
      have e2 := chi_val hl hl2 q qb (fun i => rfl) χ b.val _ _ _ hfb y1.2 hy1.2
      have e3 := chi_val hl hl2 q qb (fun i => rfl) χ c.val _ _ _ hfc y2.1 hy2.1
      have e4 := chi_val hl hl2 q qb (fun i => rfl) χ d.val _ _ _ hfd y2.2 hy2.2
      rw [hfev]
      simp only [hα, hβ, hγ, hδ]
      rw [← e1, ← e2, ← e3, ← e4]
      obtain ⟨w, hw⟩ := hcyc.exists_generator
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hw ⟨y1, Subgroup.subset_closure ⟨g1, hy1⟩⟩)
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hw ⟨y2, Subgroup.subset_closure ⟨g2, hy2⟩⟩)
      have hi' : y1 = w.val ^ i := (congrArg Subtype.val hi).symm
      have hj' : y2 = w.val ^ j := (congrArg Subtype.val hj).symm
      rw [hi', hj']
      simp only [Prod.pow_fst, Prod.pow_snd, map_zpow, toAdd_zpow, zsmul_eq_mul]
      ring

end OMA.Aux86237

theorem OMA.solution : type_of% @OMA.S_mo_86237.main := by
  rintro Γ ⟨e⟩ hden
  exact OMA.Aux86237.mainlemma Γ e hden
