import OMAStatements.S_mo_192124
import Mathlib

open Complex MeasureTheory Set Filter Topology

namespace OMA.Aux192124
open OMA.S_mo_192124

def Q (c K n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * ((j : ℝ) + c) ^ K * x ^ j

def B (K n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (K + 1), (n : ℝ) ^ i * x ^ i * (1 - x) ^ (n - i)

lemma Q_zero (c n : ℕ) (x : ℝ) : Q c 0 n x = (1 - x) ^ n := by
  unfold Q
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pow_zero, mul_one, one_pow]
  rw [neg_pow]
  ring

lemma Q_succ (c K n : ℕ) (x : ℝ) :
    Q c (K + 1) n x = c * Q c K n x - n * x * Q (c + 1) K (n - 1) x := by
  rcases n with _ | m
  · simp [Q]; ring
  · unfold Q
    have key : ∑ j ∈ Finset.range (m + 1 + 1),
        (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * j * ((j : ℝ) + c) ^ K * x ^ j =
        -(((m + 1 : ℕ) : ℝ) * x * ∑ l ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ l * (m.choose l : ℝ) * ((l : ℝ) + (c + 1 : ℕ)) ^ K * x ^ l) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ((m + 1).choose (l + 1) : ℝ) * ((l : ℝ) + 1) = (m + 1 : ℝ) * (m.choose l : ℝ) := by
        have := Nat.add_one_mul_choose_eq m l
        exact_mod_cast this.symm
      push_cast
      have : ((l : ℝ) + 1 + c) = ((l : ℝ) + (c + 1)) := by ring
      rw [this, pow_succ, pow_succ]
      linear_combination (-(-1 : ℝ) ^ l * ((l : ℝ) + (c + 1)) ^ K * x ^ l * x) * hc
    have h1 : ∀ j ∈ Finset.range (m + 1 + 1),
        (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * ((j : ℝ) + c) ^ (K + 1) * x ^ j =
        c * ((-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * ((j : ℝ) + c) ^ K * x ^ j) +
        (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * j * ((j : ℝ) + c) ^ K * x ^ j := by
      intro j _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, key,
      Nat.add_sub_cancel]
    ring

lemma B_nonneg (K n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ B K n x := by
  unfold B
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - x := by linarith
  positivity

lemma B_mono (K n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : B K n x ≤ B (K + 1) n x := by
  unfold B
  rw [Finset.sum_range_succ _ (K + 1)]
  have : 0 ≤ 1 - x := by linarith
  have : 0 ≤ (n : ℝ) ^ (K + 1) * x ^ (K + 1) * (1 - x) ^ (n - (K + 1)) := by positivity
  linarith

lemma B_shift (K n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (n : ℝ) * x * B K (n - 1) x ≤ B (K + 1) n x := by
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_mul]; exact B_nonneg _ _ h0 h1
  · unfold B
    rw [Finset.sum_range_succ' _ (K + 1), Finset.mul_sum]
    have hx : 0 ≤ 1 - x := by linarith
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 0 * x ^ 0 * (1 - x) ^ (m + 1 - 0) := by positivity
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) this
    simp only [Nat.add_sub_cancel]
    have e : m + 1 - (i + 1) = m - i := by omega
    rw [e]
    have hm : (m : ℝ) ^ i ≤ ((m + 1 : ℕ) : ℝ) ^ i := by
      push_cast; gcongr; linarith
    have : 0 ≤ x ^ i * (1 - x) ^ (m - i) := by positivity
    calc ((m + 1 : ℕ) : ℝ) * x * ((m : ℝ) ^ i * x ^ i * (1 - x) ^ (m - i))
        = ((m + 1 : ℕ) : ℝ) * x * ((m : ℝ) ^ i * (x ^ i * (1 - x) ^ (m - i))) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * x * (((m + 1 : ℕ) : ℝ) ^ i * (x ^ i * (1 - x) ^ (m - i))) := by
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) ^ (i + 1) * x ^ (i + 1) * (1 - x) ^ (m - i) := by ring

lemma Q_bound (K : ℕ) : ∀ (c n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 →
    |Q c K n x| ≤ ((c : ℝ) + K) ^ K * B K n x := by
  induction K with
  | zero =>
    intro c n x h0 h1
    rw [Q_zero]
    simp only [B, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.sub_zero]
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) _)]
  | succ K ih =>
    intro c n x h0 h1
    rw [Q_succ]
    have hB := B_nonneg K n h0 h1
    have hB' := B_nonneg K (n - 1) h0 h1
    have e1 := ih c n h0 h1
    have e2 := ih (c + 1) (n - 1) h0 h1
    have hs := B_shift K n h0 h1
    have hm := B_mono K n h0 h1
    have hcK : ((c : ℝ) + K) ^ K ≤ ((c : ℝ) + (K + 1 : ℕ)) ^ K := by
      push_cast; gcongr; linarith
    have hcK' : (((c + 1 : ℕ) : ℝ) + K) ^ K = ((c : ℝ) + (K + 1 : ℕ)) ^ K := by
      push_cast; ring_nf
    rw [hcK'] at e2
    have hP : 0 ≤ ((c : ℝ) + (K + 1 : ℕ)) ^ K := by positivity
    have hnx : 0 ≤ (n : ℝ) * x := by positivity
    calc |(c : ℝ) * Q c K n x - n * x * Q (c + 1) K (n - 1) x|
        ≤ (c : ℝ) * |Q c K n x| + (n * x) * |Q (c + 1) K (n - 1) x| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hnx, Nat.abs_cast]
      _ ≤ (c : ℝ) * (((c : ℝ) + (K + 1 : ℕ)) ^ K * B (K + 1) n x) +
            (n * x) * (((c : ℝ) + (K + 1 : ℕ)) ^ K * B K (n - 1) x) := by
          gcongr
          exact e1.trans (mul_le_mul hcK hm hB hP)
      _ = ((c : ℝ) + (K + 1 : ℕ)) ^ K * ((c : ℝ) * B (K + 1) n x + (n * x * B K (n - 1) x)) := by
          ring
      _ ≤ ((c : ℝ) + (K + 1 : ℕ)) ^ K * (((c : ℝ) + (K + 1 : ℕ)) * B (K + 1) n x) := by
          gcongr
          have := B_nonneg (K + 1) n h0 h1
          have : (c : ℝ) + 1 ≤ (c : ℝ) + (K + 1 : ℕ) := by push_cast; linarith
          nlinarith
      _ = ((c : ℝ) + (K + 1 : ℕ)) ^ (K + 1) * B (K + 1) n x := by ring

def CK (K : ℕ) : ℝ := ((2 * K + 1).factorial : ℝ) + (2 * K : ℝ) ^ (2 * K + 1)

lemma xpow_exp_le (k m : ℕ) (hm : 1 ≤ m) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ k * (1 - x) ^ m ≤ (k.factorial : ℝ) / (m : ℝ) ^ k := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : (1 - x) ^ m ≤ Real.exp (-(m * x)) := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr h1) (Real.one_sub_le_exp_neg x) m
    rwa [← Real.exp_nat_mul, mul_neg] at this
  have e2 := Real.pow_div_factorial_le_exp (m * x) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at e2
  have hE : 0 < Real.exp (m * x) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity)]
  have : x ^ k * (1 - x) ^ m * (m : ℝ) ^ k ≤ (m * x) ^ k * Real.exp (-(m * x)) := by
    calc x ^ k * (1 - x) ^ m * (m : ℝ) ^ k = ((m : ℝ) ^ k * x ^ k) * (1 - x) ^ m := by ring
      _ ≤ ((m : ℝ) ^ k * x ^ k) * Real.exp (-(m * x)) := by gcongr
      _ = (m * x) ^ k * Real.exp (-(m * x)) := by ring
  calc x ^ k * (1 - x) ^ m * (m : ℝ) ^ k ≤ (m * x) ^ k * Real.exp (-(m * x)) := this
    _ ≤ Real.exp (m * x) * k.factorial * Real.exp (-(m * x)) := by
        gcongr
    _ = k.factorial := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp

lemma P_bound (K i n : ℕ) (hi : i ≤ K) (hn : 1 ≤ n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (n : ℝ) ^ i * x ^ (i + 1) * (1 - x) ^ (n - i) ≤ Real.sqrt (CK K * x / n) := by
  apply Real.le_sqrt_of_sq_le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr h1
  rw [le_div_iff₀ hnpos]
  have hfac : ((2 * i + 1).factorial : ℝ) ≤ (2 * K + 1).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hpowK : 0 ≤ (2 * K : ℝ) ^ (2 * K + 1) := by positivity
  by_cases hni : 2 * i ≤ n
  · set m := 2 * (n - i) with hm
    have hm1 : 1 ≤ m := by omega
    have hmn : (n : ℝ) ≤ m := by
      rw [hm]; push_cast [Nat.cast_sub (show i ≤ n by omega)]
      have : (2 * i : ℝ) ≤ n := by exact_mod_cast hni
      linarith
    have hA := xpow_exp_le (2 * i + 1) m hm1 h0 h1
    have hA' : x ^ (2 * i + 1) * (1 - x) ^ m ≤ ((2 * i + 1).factorial : ℝ) / (n : ℝ) ^ (2 * i + 1) := by
      refine hA.trans ?_
      gcongr
    have eq : ((n : ℝ) ^ i * x ^ (i + 1) * (1 - x) ^ (n - i)) ^ 2 * n =
        (n : ℝ) ^ (2 * i + 1) * x * (x ^ (2 * i + 1) * (1 - x) ^ m) := by
      rw [hm, mul_comm 2 (n - i), pow_mul]; ring
    rw [eq]
    have hnp : (0 : ℝ) < (n : ℝ) ^ (2 * i + 1) := by positivity
    calc (n : ℝ) ^ (2 * i + 1) * x * (x ^ (2 * i + 1) * (1 - x) ^ m)
        ≤ (n : ℝ) ^ (2 * i + 1) * x * (((2 * i + 1).factorial : ℝ) / (n : ℝ) ^ (2 * i + 1)) := by
          gcongr
      _ = ((2 * i + 1).factorial : ℝ) * x := by field_simp
      _ ≤ CK K * x := by
          unfold CK; gcongr; linarith
  · rw [not_le] at hni
    have hnK : (n : ℝ) ≤ 2 * K := by exact_mod_cast (show n ≤ 2 * K by omega)
    have h1' : (1 - x) ^ (n - i) ≤ 1 := pow_le_one₀ hx1 (by linarith)
    have hxp : x ^ (i + 1) ≤ 1 := pow_le_one₀ h0 h1
    have hxp2 : x ^ (2 * i + 2) ≤ x := by
      calc x ^ (2 * i + 2) = x * x ^ (2 * i + 1) := by ring
        _ ≤ x * 1 := by gcongr; exact pow_le_one₀ h0 h1
        _ = x := by ring
    have hn2i : (n : ℝ) ^ (2 * i) ≤ (2 * K : ℝ) ^ (2 * K) := by
      calc (n : ℝ) ^ (2 * i) ≤ (2 * K : ℝ) ^ (2 * i) := by gcongr
        _ ≤ (2 * K : ℝ) ^ (2 * K) := by
          apply pow_le_pow_right₀ _ (by omega)
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
    calc ((n : ℝ) ^ i * x ^ (i + 1) * (1 - x) ^ (n - i)) ^ 2 * n
        = (n : ℝ) ^ (2 * i) * x ^ (2 * i + 2) * ((1 - x) ^ (n - i)) ^ 2 * n := by ring
      _ ≤ (2 * K : ℝ) ^ (2 * K) * x * 1 * (2 * K) := by
          gcongr
          · exact pow_le_one₀ (by positivity) h1'
      _ = (2 * K : ℝ) ^ (2 * K + 1) * x := by ring
      _ ≤ CK K * x := by
          unfold CK; gcongr
          have : (0 : ℝ) ≤ (2 * K + 1).factorial := by positivity
          linarith

lemma integrable_cpow_exp (w : ℂ) (hw : 0 < w.re) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * cexp (-(r * t))) (Ioi 0) := by
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (s := w.re - 1) (p := 1) (b := r)
    (by linarith) one_pos hr
  refine (hI.norm).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_exp, Real.rpow_one]
    simp only [sub_re, one_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring_nf)

lemma rep (K n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    Gamma w * ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ ((K : ℂ) - w) =
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * ((Real.exp (-t) * Q 1 K n (Real.exp (-t)) : ℝ) : ℂ) := by
  have hj : ∀ j : ℕ, Gamma w * ((j : ℂ) + 1) ^ ((K : ℂ) - w) =
      ((j : ℂ) + 1) ^ K * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * cexp (-((((j : ℝ) + 1 : ℝ) : ℂ) * t)) := by
    intro j
    have hr : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [integral_cpow_mul_exp_neg_mul_Ioi hw hr]
    have hb : ((j : ℂ) + 1) ≠ 0 := by
      have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hr.ne'
    rw [cpow_sub _ _ hb, cpow_natCast]
    have h2 : (1 / (((j : ℝ) + 1 : ℝ) : ℂ)) ^ w = (((j : ℂ) + 1) ^ w)⁻¹ := by
      rw [one_div, inv_cpow]
      · push_cast; ring_nf
      · rw [show ((((j : ℝ) + 1 : ℝ) : ℂ)) = (((j + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.arg_ofReal_of_nonneg (by positivity)]
        exact Real.pi_ne_zero.symm
    rw [h2]
    have : ((j : ℂ) + 1) ^ w ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; tauto
    field_simp
  have lhs : Gamma w * ∑ j ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ ((K : ℂ) - w) =
      ∑ j ∈ Finset.range (n + 1), ∫ t in Ioi (0 : ℝ),
        ((-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ K) *
          ((t : ℂ) ^ (w - 1) * cexp (-((((j : ℝ) + 1 : ℝ) : ℂ) * t))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    have := hj j
    calc Gamma w * ((-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ ((K : ℂ) - w))
        = (-1 : ℂ) ^ j * (n.choose j : ℂ) * (Gamma w * ((j : ℂ) + 1) ^ ((K : ℂ) - w)) := by ring
      _ = _ := by rw [this]; ring
  rw [lhs, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Q]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : cexp (-(((j : ℂ) + 1) * (t : ℂ))) = cexp (-(t : ℂ)) * cexp (-(t : ℂ)) ^ j := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    rw [e]; ring
  · intro j _
    exact (integrable_cpow_exp w hw (by positivity)).const_mul _

noncomputable def G (M : ℕ) (t : ℝ) : ℝ := (1 + t ^ (M : ℝ)) * Real.exp (-(1 / 2) * t)

lemma G_int (M : ℕ) : IntegrableOn (G M) (Ioi 0) := by
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := 1 / 2)
    (by norm_num) one_pos (by norm_num)
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (M : ℝ)) (p := 1) (b := 1 / 2)
    (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith) one_pos (by norm_num)
  refine (h0.add h1).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [G, Real.rpow_zero, Real.rpow_one, one_mul, Pi.add_apply]
  ring

noncomputable def CB (K M : ℕ) : ℝ :=
  (1 + K : ℝ) ^ K * (K + 1) * Real.sqrt (CK K) * ∫ t in Ioi (0 : ℝ), G M t

lemma int_bound (K M n : ℕ) (w : ℂ) (h1 : 1 ≤ w.re) (h2 : w.re ≤ M + 1) (hn : 1 ≤ n) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) * ((Real.exp (-t) * Q 1 K n (Real.exp (-t)) : ℝ) : ℂ)‖
      ≤ CB K M / Real.sqrt n := by
  set A : ℝ := (1 + K : ℝ) ^ K * (K + 1) * Real.sqrt (CK K) / Real.sqrt n with hA
  have hRHS : CB K M / Real.sqrt n = ∫ t in Ioi (0 : ℝ), A * G M t := by
    rw [integral_const_mul, hA, CB]; ring
  rw [hRHS]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hCK : 0 ≤ CK K := by unfold CK; positivity
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
    ((G_int M).const_mul A) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  set x := Real.exp (-t) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := by rw [hx]; exact Real.exp_le_one_iff.mpr (by linarith)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_real, Real.norm_eq_abs]
  simp only [sub_re, one_re]
  have hpow : t ^ (w.re - 1) ≤ 1 + t ^ (M : ℝ) := by
    rcases le_total t 1 with h | h
    · have : t ^ (w.re - 1) ≤ 1 := Real.rpow_le_one ht'.le h (by linarith)
      have : 0 ≤ t ^ (M : ℝ) := by positivity
      linarith
    · have : t ^ (w.re - 1) ≤ t ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      linarith
  have hsx : Real.sqrt x = Real.exp (-(1 / 2) * t) := by
    rw [hx, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hQ : |x * Q 1 K n x| ≤ A * Real.exp (-(1 / 2) * t) := by
    rw [abs_mul, abs_of_nonneg hx0]
    have hb := Q_bound K 1 n hx0 hx1
    push_cast at hb
    have hP : x * B K n x ≤ (K + 1) * Real.sqrt (CK K * x / n) := by
      unfold B
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.range (K + 1), x * ((n : ℝ) ^ i * x ^ i * (1 - x) ^ (n - i))
          ≤ ∑ i ∈ Finset.range (K + 1), Real.sqrt (CK K * x / n) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have := P_bound K i n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hn hx0 hx1
            calc x * ((n : ℝ) ^ i * x ^ i * (1 - x) ^ (n - i))
                = (n : ℝ) ^ i * x ^ (i + 1) * (1 - x) ^ (n - i) := by ring
              _ ≤ _ := this
        _ = (K + 1) * Real.sqrt (CK K * x / n) := by simp
    have hs : Real.sqrt (CK K * x / n) = Real.sqrt (CK K) / Real.sqrt n * Real.sqrt x := by
      rw [Real.sqrt_div' _ (Nat.cast_nonneg n), Real.sqrt_mul hCK]; ring
    rw [hs, hsx] at hP
    have hK : (0 : ℝ) ≤ (1 + K) ^ K := by positivity
    calc x * |Q 1 K n x| ≤ x * ((1 + K) ^ K * B K n x) := by gcongr
      _ = (1 + K) ^ K * (x * B K n x) := by ring
      _ ≤ (1 + K) ^ K * ((K + 1) * (Real.sqrt (CK K) / Real.sqrt n * Real.exp (-(1 / 2) * t))) := by
          gcongr
      _ = A * Real.exp (-(1 / 2) * t) := by rw [hA]; ring
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  calc t ^ (w.re - 1) * |x * Q 1 K n x| ≤ (1 + t ^ (M : ℝ)) * (A * Real.exp (-(1 / 2) * t)) := by
        gcongr
    _ = A * G M t := by unfold G; ring

lemma hasse_zero (s : ℂ) : hasseTerm s 0 = 1 := by
  simp [hasseTerm]

lemma sqrt_mul_ge (n : ℕ) : ((n : ℝ) ^ (3 / 2 : ℝ)) ≤ Real.sqrt n * ((n : ℝ) + 1) := by
  have h : ((n : ℝ) ^ (3 / 2 : ℝ)) = Real.sqrt n * n := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' (Nat.cast_nonneg n) (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h]
  gcongr
  linarith

lemma hasse_bound (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ < R → ∀ n : ℕ, 1 ≤ n →
    ‖hasseTerm s n‖ ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  set K : ℕ := ⌈R⌉₊ + 2 with hK
  set M : ℕ := 2 * K with hM
  have hRK : R ≤ (K : ℝ) - 2 := by
    rw [hK]; push_cast; have := Nat.le_ceil R; linarith
  obtain ⟨Bd, hBd⟩ := (isCompact_closedBall ((K : ℂ) - 1) R).exists_bound_of_continuousOn
    (differentiable_one_div_Gamma.continuous.continuousOn)
  have hCB : 0 ≤ CB K M := by
    unfold CB
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), G M t := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      unfold G; have : (0 : ℝ) ≤ t := le_of_lt ht; positivity
    have : 0 ≤ CK K := by unfold CK; positivity
    positivity
  refine ⟨max Bd 0 * CB K M, by positivity, ?_⟩
  intro s hs n hn
  set w : ℂ := s - 1 + K with hw
  have hre : |s.re| ≤ ‖s‖ := abs_re_le_norm s
  have hw1 : 1 ≤ w.re := by
    rw [hw]; simp; have := abs_le.mp hre; linarith
  have hw2 : w.re ≤ M + 1 := by
    rw [hw, hM]; simp; have := abs_le.mp hre; linarith
  have hrep := rep K n w (by linarith)
  have hexp : (K : ℂ) - w = 1 - s := by rw [hw]; ring
  rw [hexp] at hrep
  have hG : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hwb : w ∈ Metric.closedBall ((K : ℂ) - 1) R := by
    rw [Metric.mem_closedBall, dist_eq_norm, hw]
    have : s - 1 + (K : ℂ) - ((K : ℂ) - 1) = s := by ring
    rw [this]; exact hs.le
  have hB := hBd w hwb
  have hsum : ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ (1 - s) =
      (Gamma w)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) *
        ((Real.exp (-t) * Q 1 K n (Real.exp (-t)) : ℝ) : ℂ) := by
    rw [← hrep]; field_simp
  have hI := int_bound K M n w hw1 hw2 hn
  have hnorm : ‖∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ (1 - s)‖
      ≤ max Bd 0 * (CB K M / Real.sqrt n) := by
    rw [hsum, norm_mul]
    gcongr
    · exact hB.trans (le_max_left _ _)
    · exact (norm_integral_le_integral_norm _).trans hI
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold hasseTerm
  rw [norm_div]
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn1, div_le_iff₀ (by positivity)]
  refine hnorm.trans ?_
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have h32 : 0 < ((n : ℝ) ^ (3 / 2 : ℝ)) := by positivity
  have hge := sqrt_mul_ge n
  have hC : 0 ≤ max Bd 0 * CB K M := by positivity
  rw [mul_div_assoc', div_le_iff₀ hsq]
  calc max Bd 0 * CB K M = max Bd 0 * CB K M * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ)) := by
        field_simp
    _ ≤ max Bd 0 * CB K M * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (Real.sqrt n * ((n : ℝ) + 1)) := by
        gcongr
    _ = _ := by ring

lemma summable_u (C : ℝ) :
    Summable (fun n : ℕ => C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ + (if n = 0 then 1 else 0)) :=
  ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left C).add (hasSum_ite_eq 0 1).summable

lemma hasse_le_u (R : ℝ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ s : ℂ, ‖s‖ < R → ∀ n : ℕ, 1 ≤ n → ‖hasseTerm s n‖ ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
    (s : ℂ) (hs : ‖s‖ < R) (n : ℕ) :
    ‖hasseTerm s n‖ ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ + (if n = 0 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [hasse_zero]
  · have := hC s hs n h
    simp only [show n ≠ 0 by omega, if_false, add_zero]; exact this

lemma hasse_summable (s : ℂ) : Summable (fun n : ℕ => ‖hasseTerm s n‖) := by
  obtain ⟨C, hC0, hC⟩ := hasse_bound (‖s‖ + 1)
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (hasse_le_u _ C hC0 hC s (by linarith) ) (summable_u C)

lemma hasse_term_diff (n : ℕ) : Differentiable ℂ (fun s => hasseTerm s n) := by
  intro s
  unfold hasseTerm
  apply DifferentiableAt.div_const
  apply DifferentiableAt.fun_sum
  intro j _
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.const_cpow (by fun_prop)
  left
  have : ((j : ℂ) + 1) = (((j + 1 : ℕ)) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast Nat.succ_ne_zero j

lemma hasse_diff : Differentiable ℂ (fun s => ∑' n, hasseTerm s n) := by
  intro s0
  obtain ⟨C, hC0, hC⟩ := hasse_bound (‖s0‖ + 1)
  have hD : DifferentiableOn ℂ (fun s => ∑' n, hasseTerm s n) (Metric.ball 0 (‖s0‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm (summable_u C)
      (fun n => (hasse_term_diff n).differentiableOn) Metric.isOpen_ball ?_
    intro n s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    exact hasse_le_u _ C hC0 hC s hs n
  exact hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

lemma summable_u' (C D : ℝ) :
    Summable (fun n : ℕ => C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ + (if n = 0 then D else 0)) :=
  ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left C).add (hasSum_ite_eq 0 D).summable

lemma inv_cast_cpow (m : ℕ) (a : ℂ) :
    (1 / ((((m : ℝ) + 1 : ℝ)) : ℂ)) ^ a = 1 / ((m : ℂ) + 1) ^ a := by
  rw [one_div, inv_cpow, one_div]
  · push_cast; ring_nf
  · rw [show ((((m : ℝ) + 1 : ℝ) : ℂ)) = (((m + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm

noncomputable def F (w : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (w - 1) * ((Real.exp (-t) * (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1) : ℝ) : ℂ)

noncomputable def H (w : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (w + 1 - 1) * cexp (-((((m : ℝ) + 1 : ℝ) : ℂ) * t))

lemma step1 (s : ℂ) (hs : 2 < s.re) (n : ℕ) :
    Gamma (s - 1) * hasseTerm s n = ∫ t in Ioi (0 : ℝ), F (s - 1) n t := by
  have h := rep 0 n (s - 1) (by simp; linarith)
  have e : ((0 : ℕ) : ℂ) - (s - 1) = 1 - s := by push_cast; ring
  rw [e] at h
  unfold hasseTerm
  rw [mul_div_assoc', h, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [F, Q_zero]
  push_cast
  ring

lemma F_integrable (w : ℂ) (hw : 0 < w.re) (n : ℕ) : IntegrableOn (F w n) (Ioi 0) := by
  have hI := (integrable_cpow_exp w hw (r := 1) one_pos).norm
  refine hI.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · apply Complex.continuous_ofReal.continuousAt.comp
      fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    have hx : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hx1 : 1 - Real.exp (-t) ≤ 1 := by have := Real.exp_pos (-t); linarith
    rw [abs_of_nonneg (by positivity), Complex.norm_exp]
    simp only [ofReal_one, one_mul, neg_re, ofReal_re]
    have h1 : (1 - Real.exp (-t)) ^ n ≤ 1 := pow_le_one₀ hx hx1
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos (-t)
    nlinarith

lemma tsum_pointwise (w : ℂ) (t : ℝ) (ht : 0 < t) :
    ∑' n, F w n t = ∑' m, H w m t := by
  set r := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set x := 1 - r with hx
  have hx0 : 0 < x := by linarith
  have hx1 : |x| < 1 := by rw [abs_of_pos hx0]; linarith
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx1
  have e1 : -Real.log (1 - x) = t := by
    rw [hx, sub_sub_cancel, hr, Real.log_exp]; ring
  rw [e1] at hlog
  have hS : HasSum (fun n : ℕ => Real.exp (-t) * (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1))
      (t * (r / x)) := by
    have := hlog.mul_right (r / x)
    have e : (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) * (r / x)) =
        (fun n : ℕ => Real.exp (-t) * (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) := by
      funext n
      rw [← hr, ← hx]
      field_simp
      ring
    rw [e] at this
    exact this
  have hF : HasSum (fun n => F w n t) ((t : ℂ) ^ (w - 1) * ((t * (r / x) : ℝ) : ℂ)) := by
    simp only [F]
    exact (Complex.hasSum_ofReal.mpr hS).mul_left _
  have hgeo : HasSum (fun m : ℕ => r ^ (m + 1)) (r / x) := by
    have := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
    have e : (fun i : ℕ => r * r ^ i) = (fun m : ℕ => r ^ (m + 1)) := by funext m; ring
    rw [e, ← div_eq_mul_inv, ← hx] at this
    exact this
  have hH : HasSum (fun m => H w m t) ((t : ℂ) ^ (w - 1) * ((t * (r / x) : ℝ) : ℂ)) := by
    have := (Complex.hasSum_ofReal.mpr hgeo).mul_left ((t : ℂ) ^ (w - 1) * (t : ℂ))
    have e : (fun m : ℕ => (t : ℂ) ^ (w - 1) * (t : ℂ) * ((r ^ (m + 1) : ℝ) : ℂ)) =
        (fun m => H w m t) := by
      funext m
      simp only [H]
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [show w + 1 - 1 = (w - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
      rw [hr, Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
      congr 2
      push_cast; ring
    have e2 : (t : ℂ) ^ (w - 1) * (t : ℂ) * ((r / x : ℝ) : ℂ) =
        (t : ℂ) ^ (w - 1) * ((t * (r / x) : ℝ) : ℂ) := by push_cast; ring
    rw [e, e2] at this
    exact this
  rw [hF.tsum_eq, hH.tsum_eq]

lemma hasse_identity (s : ℂ) (hs : 2 < s.re) :
    ∑' n, hasseTerm s n = (s - 1) * riemannZeta s := by
  set w : ℂ := s - 1 with hw
  have hwre : w.re = s.re - 1 := by rw [hw]; simp
  have hw1 : 1 < w.re := by linarith
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw1; linarith
  have hGw : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  set M : ℕ := ⌈w.re⌉₊ with hM
  have hwM : w.re ≤ M + 1 := by have := Nat.le_ceil w.re; linarith
  -- summability of the integral norms
  have hnormF : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F w n t‖ =
      (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) * ((Real.exp (-t) * Q 1 0 n (Real.exp (-t)) : ℝ) : ℂ)‖)
        / ((n : ℝ) + 1) := by
    intro n
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [F, Q_zero]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    ring
  have hsumF : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F w n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => setIntegral_nonneg measurableSet_Ioi
      (fun t _ => norm_nonneg _)) (fun n => ?_) (summable_u' (CB 0 M) (∫ t in Ioi (0 : ℝ), ‖F w 0 t‖))
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : (0 : ℝ) ≤ CB 0 M * (((0 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Nat.cast_zero, Real.zero_rpow (by norm_num), inv_zero, mul_zero]
      simp only [if_true]; linarith
    · simp only [show n ≠ 0 by omega, if_false, add_zero]
      rw [hnormF n]
      have hI := int_bound 0 M n w hw1.le hwM h
      have hnpos : (0 : ℝ) < n := by exact_mod_cast h
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
      have hge := sqrt_mul_ge n
      have h32 : 0 < ((n : ℝ) ^ (3 / 2 : ℝ)) := by positivity
      rw [div_le_iff₀ (by positivity)]
      refine hI.trans ?_
      rw [div_le_iff₀ hsq]
      have hCB : 0 ≤ CB 0 M := by
        unfold CB
        have : 0 ≤ ∫ t in Ioi (0 : ℝ), G M t := by
          refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
          unfold G; have : (0 : ℝ) ≤ t := le_of_lt ht; positivity
        have : 0 ≤ CK 0 := by unfold CK; positivity
        positivity
      calc CB 0 M = CB 0 M * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ)) := by
            field_simp
        _ ≤ CB 0 M * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (Real.sqrt n * ((n : ℝ) + 1)) := by gcongr
        _ = _ := by ring
  have hint := integral_tsum_of_summable_integral_norm
    (fun n => (F_integrable w (by linarith) n)) hsumF
  have hpt : ∫ t in Ioi (0 : ℝ), ∑' n, F w n t = ∫ t in Ioi (0 : ℝ), ∑' m, H w m t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => tsum_pointwise w t ht
  -- the second interchange
  have hHint : ∀ m : ℕ, Integrable (H w m) (volume.restrict (Ioi 0)) := fun m =>
    integrable_cpow_exp (w + 1) (by simp; linarith) (r := (m : ℝ) + 1) (by positivity)
  have hnormH : ∀ m : ℕ, ∫ t in Ioi (0 : ℝ), ‖H w m t‖ =
      (1 / ((m : ℝ) + 1)) ^ (w.re + 1) * Real.Gamma (w.re + 1) := by
    intro m
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [H]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_exp]
    congr 1
    · congr 1; simp
  have hsumH : Summable (fun m : ℕ => ∫ t in Ioi (0 : ℝ), ‖H w m t‖) := by
    simp_rw [hnormH]
    refine Summable.mul_right _ ?_
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (show 1 < w.re + 1 by linarith))
    refine h.congr fun m => ?_
    rw [one_div, Real.inv_rpow (by positivity)]
    push_cast; ring_nf
  have hint2 := integral_tsum_of_summable_integral_norm hHint hsumH
  have hval : ∀ m : ℕ, ∫ t in Ioi (0 : ℝ), H w m t = 1 / ((m : ℂ) + 1) ^ s * Gamma s := by
    intro m
    have := integral_cpow_mul_exp_neg_mul_Ioi (a := w + 1) (r := (m : ℝ) + 1) (by simp; linarith)
      (by positivity)
    simp only [H]
    rw [this, inv_cast_cpow]
    rw [hw, sub_add_cancel]
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (show 1 < s.re by linarith)
  have hGs : Gamma s = w * Gamma w := by
    rw [show s = w + 1 by rw [hw]; ring]; exact Gamma_add_one w hw0
  have key : Gamma w * ∑' n, hasseTerm s n = Gamma w * (w * riemannZeta s) := by
    rw [← tsum_mul_left]
    have e1 : (fun n => Gamma w * hasseTerm s n) = (fun n => ∫ t in Ioi (0 : ℝ), F w n t) := by
      funext n; exact step1 s hs n
    rw [e1, hint, hpt, ← hint2]
    simp_rw [hval]
    rw [tsum_mul_right, ← hzeta, hGs]
    ring
  have := mul_left_cancel₀ hGw key
  rw [this]

lemma hd_cpow (c : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).hasDerivAt.comp_ofReal

lemma hd_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

lemma cont_cpow (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (uIcc a b) := by
  intro x hx
  have hx0 : 0 < x := by
    rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).continuousWithinAt

/-- The trapezoid error with its Peano kernel. -/
lemma trap_kernel (s : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (((b - a) / 2 : ℝ) : ℂ) * ((a : ℂ) ^ (-s) + (b : ℂ) ^ (-s)) - ∫ x in a..b, (x : ℂ) ^ (-s) =
    ∫ x in a..b, (((x - a) * (b - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := by
    intro x hx; rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  let Ψ : ℝ → ℂ := fun x => (((x - a) * (b - x) / 2 : ℝ) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) -
    ((((a + b) / 2 - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s)
  have hΨ : ∀ x ∈ uIcc a b, HasDerivAt Ψ
      ((((x - a) * (b - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) + (x : ℂ) ^ (-s)) x := by
    intro x hx
    have hx0 := hpos x hx
    have h1 := hd_cpow (-s - 1) x hx0
    have h2 := hd_cpow (-s) x hx0
    have hφ : HasDerivAt (fun y : ℝ => (((y - a) * (b - y) / 2 : ℝ) : ℂ))
        ((((b - x) - (x - a)) / 2 : ℝ) : ℂ) x := by
      have : HasDerivAt (fun y : ℝ => (y - a) * (b - y) / 2) (((b - x) - (x - a)) / 2) x := by
        have := (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).const_sub b)).div_const 2
        exact this.congr_deriv (by ring)
      exact this.ofReal_comp
    have hφ' : HasDerivAt (fun y : ℝ => ((((a + b) / 2 - y) : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x := by
      have : HasDerivAt (fun y : ℝ => (a + b) / 2 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub ((a + b) / 2)
      exact this.ofReal_comp
    have := (hφ.mul (h1.const_mul (-s))).sub (hφ'.mul h2)
    refine this.congr_deriv ?_
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    rw [show -s - 1 - 1 = -s - 2 by ring]
    push_cast
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ => (((x - a) * (b - x) / 2 : ℝ) : ℂ) *
      (s * (s + 1) * (x : ℂ) ^ (-s - 2))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    · exact continuousOn_const.mul (cont_cpow _ ha hab)
  have hint2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a b :=
    (cont_cpow _ ha hab).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hFTC
  have hΨb : Ψ b = (((b - a) / 2 : ℝ) : ℂ) * (b : ℂ) ^ (-s) := by
    simp only [Ψ]; push_cast; ring
  have hΨa : Ψ a = -((((b - a) / 2 : ℝ) : ℂ) * (a : ℂ) ^ (-s)) := by
    simp only [Ψ]; push_cast; ring
  rw [hΨb, hΨa] at hFTC
  linear_combination -hFTC

lemma trap_bound (s : ℂ) (hs : -1 < s.re) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, (((x - a) * (b - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2))‖ ≤
      ((b - a) * (b - a) / 2 * (‖s‖ * ‖s + 1‖) * a ^ (-s.re - 2)) * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have hx0 : 0 < x := lt_trans ha hx.1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos hx0]
  have h1 : |(x - a) * (b - x) / 2| ≤ (b - a) * (b - a) / 2 := by
    rw [abs_of_nonneg (by have := hx.1; have := hx.2; apply div_nonneg _ (by norm_num); nlinarith)]
    have := hx.1; have := hx.2
    gcongr
  have h2 : x ^ (-s - 2).re ≤ a ^ (-s.re - 2) := by
    have : (-s - 2).re = -s.re - 2 := by simp
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha hx.1.le (by linarith)
  have h3 : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
  calc |(x - a) * (b - x) / 2| * (‖s‖ * ‖s + 1‖ * x ^ (-s - 2).re)
      ≤ (b - a) * (b - a) / 2 * (‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2)) := by
        gcongr
    _ = _ := by ring

lemma integral_closed (s : ℂ) (hs : s ≠ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (x : ℂ) ^ (-s) = ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
  rw [integral_cpow (Or.inr ⟨?_, ?_⟩)]
  · rw [show -s + 1 = 1 - s by ring]
  · intro h; apply hs; linear_combination -h
  · rw [uIcc_of_le hab]; intro h; exact absurd h.1 (not_le.mpr ha)

lemma cast1 (n : ℕ) : ((((n : ℝ) + 1 : ℝ)) : ℂ) = (n : ℂ) + 1 := by push_cast; ring

lemma trap_eq (s : ℂ) (n : ℕ) : trapezoidTerm s n =
    ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + 1),
      (((x - ((n : ℝ) + 1)) * (((n : ℝ) + 1 + 1) - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) := by
  rw [← trap_kernel s (by positivity) (by linarith)]
  simp only [trapezoidTerm, invPower]
  push_cast
  ring

lemma trap_norm (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    ‖trapezoidTerm s n‖ ≤ (‖s‖ + 1) ^ 3 * ((n : ℝ) + 1) ^ (-(s.re + 2)) := by
  rw [trap_eq]
  refine (trap_bound s hs (by positivity) (by linarith)).trans ?_
  have hp : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 2) := by positivity
  have h1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by
    refine (norm_add_le _ _).trans ?_; simp
  have h2 : ‖s‖ * ‖s + 1‖ ≤ (‖s‖ + 1) ^ 3 := by
    have := norm_nonneg s
    calc ‖s‖ * ‖s + 1‖ ≤ (‖s‖ + 1) * (‖s‖ + 1) := by gcongr; linarith
      _ ≤ (‖s‖ + 1) ^ 3 := by nlinarith
  rw [show -(s.re + 2) = -s.re - 2 by ring]
  have e : ((n : ℝ) + 1 + 1 - ((n : ℝ) + 1)) = 1 := by ring
  rw [e, abs_one]
  calc 1 * 1 / 2 * (‖s‖ * ‖s + 1‖) * ((n : ℝ) + 1) ^ (-s.re - 2) * 1
      ≤ 1 * ((‖s‖ + 1) ^ 3) * ((n : ℝ) + 1) ^ (-s.re - 2) * 1 := by
        gcongr
        have := norm_nonneg s
        have : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
        linarith
    _ = _ := by ring

lemma trap_closed (s : ℂ) (hs : s ≠ 1) (n : ℕ) : trapezoidTerm s n =
    (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 -
      (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s) := by
  simp only [trapezoidTerm, invPower]
  rw [integral_closed s hs (by positivity) (by linarith)]
  push_cast
  ring_nf

/-- The two-panel trapezoid error over `[n+1, n+3]`. -/
noncomputable def S2 (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 3) ^ (-s) -
    (((n : ℂ) + 3) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s)

lemma S2_norm (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) (n : ℕ) :
    ‖S2 s n‖ ≤ 4 * (‖s‖ * ‖s + 1‖) * ((n : ℝ) + 1) ^ (-s.re - 2) := by
  have hk := trap_kernel s (a := (n : ℝ) + 1) (b := (n : ℝ) + 3) (by positivity) (by linarith)
  rw [integral_closed s hs1 (by positivity) (by linarith)] at hk
  have e : S2 s n = (((((n : ℝ) + 3) - ((n : ℝ) + 1)) / 2 : ℝ) : ℂ) *
      (((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s) + ((((n : ℝ) + 3 : ℝ)) : ℂ) ^ (-s)) -
      ((((((n : ℝ) + 3 : ℝ)) : ℂ) ^ (1 - s) - ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (1 - s)) / (1 - s)) := by
    simp only [S2]; push_cast; ring_nf
  rw [e, hk]
  refine (trap_bound s hs (by positivity) (by linarith)).trans (le_of_eq ?_)
  rw [show ((n : ℝ) + 3 - ((n : ℝ) + 1)) = 2 by ring, abs_two]
  ring

lemma ne_zero_cast (n : ℕ) (c : ℕ) (hc : 0 < c) : ((n : ℂ) + c) ≠ 0 := by
  have : ((n : ℂ) + c) = ((n + c : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by omega : n + c ≠ 0)

lemma sym_eq (s : ℂ) (hs1 : s ≠ 1) (n : ℕ) : symmetricTerm s n = (s - 1) * S2 s n := by
  have h1 := ne_zero_cast n 1 one_pos
  have h3 := ne_zero_cast n 3 (by norm_num)
  have e1 : (n : ℂ) + 2 + 1 = (n : ℂ) + 3 := by ring
  have e2 : (n : ℂ) + 2 - 1 = (n : ℂ) + 1 := by ring
  simp only [symmetricTerm, S2]
  rw [e1, e2]
  push_cast at h1 h3
  have p3 : ((n : ℂ) + 3) ^ (1 - s) = ((n : ℂ) + 3) * ((n : ℂ) + 3) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, cpow_add _ _ h3, cpow_one]
  have p1 : ((n : ℂ) + 1) ^ (1 - s) = ((n : ℂ) + 1) * ((n : ℂ) + 1) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, cpow_add _ _ h1, cpow_one]
  rw [p3, p1, cpow_neg, cpow_neg]
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have q1 : ((n : ℂ) + 1) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have q3 : ((n : ℂ) + 3) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  field_simp
  ring

lemma sym_norm (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) (n : ℕ) :
    ‖symmetricTerm s n‖ ≤ 4 * (‖s‖ + 1) ^ 3 * ((n : ℝ) + 1) ^ (-(s.re + 2)) := by
  rw [sym_eq s hs1, norm_mul]
  have hS := S2_norm s hs hs1 n
  have h1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by refine (norm_add_le _ _).trans ?_; simp
  have h2 : ‖s - 1‖ ≤ ‖s‖ + 1 := by refine (norm_sub_le _ _).trans ?_; simp
  have hp : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 2) := by positivity
  rw [show -(s.re + 2) = -s.re - 2 by ring]
  have := norm_nonneg s
  calc ‖s - 1‖ * ‖S2 s n‖ ≤ (‖s‖ + 1) * (4 * (‖s‖ * ‖s + 1‖) * ((n : ℝ) + 1) ^ (-s.re - 2)) := by
        gcongr
    _ ≤ (‖s‖ + 1) * (4 * ((‖s‖ + 1) * (‖s‖ + 1)) * ((n : ℝ) + 1) ^ (-s.re - 2)) := by
        gcongr; linarith
    _ = 4 * (‖s‖ + 1) ^ 3 * ((n : ℝ) + 1) ^ (-s.re - 2) := by ring

lemma summable_rpow_shift (p : ℝ) (hp : 1 < p) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine this.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]; push_cast; rfl

lemma diffOn_tsum_bound (F : ℕ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hsub : ∀ s ∈ U, -1 < s.re) (hF : ∀ n, DifferentiableOn ℂ (F n) U) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ n, ∀ s ∈ U, ‖F n s‖ ≤ c * (‖s‖ + 1) ^ 3 * ((n : ℝ) + 1) ^ (-(s.re + 2))) :
    DifferentiableOn ℂ (fun s => ∑' n, F n s) U := by
  intro s0 hs0
  have hs0re := hsub s0 hs0
  set δ := min 1 ((s0.re + 1) / 2) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  set V := Metric.ball s0 δ ∩ U with hV
  have hVo : IsOpen V := Metric.isOpen_ball.inter hU
  set q := (s0.re - 1) / 2 with hq
  have hbV : ∀ n, ∀ s ∈ V, ‖F n s‖ ≤ c * (‖s0‖ + 2) ^ 3 * ((n : ℝ) + 1) ^ (-(q + 2)) := by
    intro n s hs
    have hsU := hs.2
    have hsb : ‖s - s0‖ < δ := by
      have := hs.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ (s0.re + 1) / 2 := min_le_right _ _
    have hn1 : ‖s‖ ≤ ‖s0‖ + 1 := by
      have := norm_le_norm_add_norm_sub' s s0
      have := norm_sub_rev s s0
      linarith [norm_le_insert' s s0]
    have hre : q ≤ s.re := by
      have h := abs_re_le_norm (s - s0)
      rw [sub_re] at h
      have := (abs_le.mp h).1
      rw [hq]; linarith
    refine (hb n s hsU).trans ?_
    have h1 : (‖s‖ + 1) ^ 3 ≤ (‖s0‖ + 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : ((n : ℝ) + 1) ^ (-(s.re + 2)) ≤ ((n : ℝ) + 1) ^ (-(q + 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      · linarith
    have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-(s.re + 2)) := by positivity
    calc c * (‖s‖ + 1) ^ 3 * ((n : ℝ) + 1) ^ (-(s.re + 2))
        ≤ c * (‖s0‖ + 2) ^ 3 * ((n : ℝ) + 1) ^ (-(s.re + 2)) := by gcongr
      _ ≤ c * (‖s0‖ + 2) ^ 3 * ((n : ℝ) + 1) ^ (-(q + 2)) := by gcongr
  have hsum : Summable (fun n : ℕ => c * (‖s0‖ + 2) ^ 3 * ((n : ℝ) + 1) ^ (-(q + 2))) :=
    (summable_rpow_shift (q + 2) (by rw [hq]; linarith)).mul_left _
  have hD := differentiableOn_tsum_of_summable_norm hsum
    (fun n => (hF n).mono inter_subset_right) hVo hbV
  have hmem : V ∈ 𝓝 s0 := hVo.mem_nhds ⟨Metric.mem_ball_self hδpos, hs0⟩
  exact (hD.differentiableAt hmem).differentiableWithinAt

lemma summable_of_bound (F : ℕ → ℂ → ℂ) (c : ℝ) (s : ℂ) (hs : -1 < s.re)
    (hb : ∀ n, ‖F n s‖ ≤ c * (‖s‖ + 1) ^ 3 * ((n : ℝ) + 1) ^ (-(s.re + 2))) :
    Summable (fun n => ‖F n s‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb
    ((summable_rpow_shift (s.re + 2) (by linarith)).mul_left _)

lemma cpow_diff (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s => c ^ f s) := fun s => (hf s).const_cpow (Or.inl hc)

lemma trap_diff (n : ℕ) : DifferentiableOn ℂ (fun s => trapezoidTerm s n) {s | s ≠ 1} := by
  have h1 := ne_zero_cast n 1 one_pos
  have h2 := ne_zero_cast n 2 two_pos
  push_cast at h1 h2
  have hD : DifferentiableOn ℂ (fun s : ℂ => (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 -
      (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s)) {s | s ≠ 1} := by
    intro s hs
    have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    apply DifferentiableAt.differentiableWithinAt
    have a1 := cpow_diff _ h1 (fun s => -s) (by fun_prop) s
    have a2 := cpow_diff _ h2 (fun s => -s) (by fun_prop) s
    have a3 := cpow_diff _ h2 (fun s => 1 - s) (by fun_prop) s
    have a4 := cpow_diff _ h1 (fun s => 1 - s) (by fun_prop) s
    exact ((a1.add a2).div_const 2).sub ((a3.sub a4).div (by fun_prop) hs')
  exact hD.congr fun s hs => trap_closed s hs n

lemma sym_diff (n : ℕ) : Differentiable ℂ (fun s => symmetricTerm s n) := by
  have h3 := ne_zero_cast n 3 (by norm_num)
  have h1 := ne_zero_cast n 1 one_pos
  push_cast at h1 h3
  have e1 : (n : ℂ) + 2 + 1 = (n : ℂ) + 3 := by ring
  have e2 : (n : ℂ) + 2 - 1 = (n : ℂ) + 1 := by ring
  intro s
  simp only [symmetricTerm]
  rw [e1, e2]
  have a1 := cpow_diff _ h3 (fun s => s) (by fun_prop) s
  have a2 := cpow_diff _ h1 (fun s => s) (by fun_prop) s
  have q1 : ((n : ℂ) + 1) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have q3 : ((n : ℂ) + 3) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  exact ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (n : ℂ) + 2 + s) s).div a1 q3).sub
    ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (n : ℂ) + 2 - s) s).div a2 q1)

lemma hasSum_p (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) (riemannZeta s) := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    refine this.congr fun n => ?_
    push_cast; rfl
  have e : (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) = (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    funext n; rw [cpow_neg, one_div]
  rw [e, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact hsum.hasSum

lemma tele_hasSum (g : ℕ → ℂ) (hg : Tendsto g atTop (𝓝 0))
    (hs : Summable (fun n => g (n + 1) - g n)) : HasSum (fun n => g (n + 1) - g n) (-g 0) := by
  rw [hs.hasSum_iff_tendsto_nat]
  have : (fun N => ∑ i ∈ Finset.range N, (g (i + 1) - g i)) = (fun N => g N - g 0) := by
    funext N; exact Finset.sum_range_sub g N
  rw [this]
  simpa using hg.sub_const (g 0)

lemma g_tendsto (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun n : ℕ => ‖((n : ℂ) + 1) ^ (1 - s)‖) = (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re - 1))) := by
    funext n
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp
  rw [h]
  exact (tendsto_rpow_neg_atTop (by linarith)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma hasSum_p1 (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) + 2) ^ (-s)) (riemannZeta s - 1) := by
  have := (hasSum_nat_add_iff' 1).mpr (hasSum_p s hs)
  have e : (fun n : ℕ => (((n + 1 : ℕ) : ℂ) + 1) ^ (-s)) = (fun n : ℕ => ((n : ℂ) + 2) ^ (-s)) := by
    funext n; push_cast; ring_nf
  have e2 : ∑ i ∈ Finset.range 1, ((i : ℂ) + 1) ^ (-s) = 1 := by simp
  rw [e2, e] at this
  exact this

noncomputable def gfun (s : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (1 - s)

lemma tele_eq (s : ℂ) (hs1 : s ≠ 1) (n : ℕ) :
    gfun s (n + 1) - gfun s n =
      (1 - s) * ((((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 - trapezoidTerm s n) := by
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [trap_closed s hs1 n]
  have e : (((n + 1 : ℕ) : ℂ) + 1) = (n : ℂ) + 2 := by push_cast; ring
  simp only [gfun]
  rw [e]
  field_simp
  ring

lemma T_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n => trapezoidTerm s n) (riemannZeta s - 1 / (s - 1) - 1 / 2) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs'' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hp := hasSum_p s hs
  have hp1 := hasSum_p1 s hs
  have hT : Summable (fun n => trapezoidTerm s n) :=
    (summable_of_bound (fun n s => trapezoidTerm s n) 1 s (by linarith)
      (fun n => by rw [one_mul]; exact trap_norm s (by linarith) n)).of_norm
  have ht_sum : Summable (fun n => gfun s (n + 1) - gfun s n) := by
    have := (((hp.summable.add hp1.summable).div_const 2).sub hT).mul_left (1 - s)
    exact this.congr fun n => (tele_eq s hs1 n).symm
  have ht := tele_hasSum (gfun s) (g_tendsto s hs) ht_sum
  have hg0 : gfun s 0 = 1 := by simp only [gfun, Nat.cast_zero, zero_add, one_cpow]
  rw [hg0] at ht
  have hfin := ((hp.add hp1).div_const 2).sub (ht.div_const (1 - s))
  have hfun : (fun n : ℕ => (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 -
      (gfun s (n + 1) - gfun s n) / (1 - s)) = (fun n : ℕ => trapezoidTerm s n) := by
    funext n
    rw [tele_eq s hs1 n, mul_div_cancel_left₀ _ hs']
    ring
  have hval : (riemannZeta s + (riemannZeta s - 1)) / 2 - -1 / (1 - s) =
      riemannZeta s - 1 / (s - 1) - 1 / 2 := by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg, neg_div, neg_neg]
    ring
  rw [hfun, hval] at hfin
  exact hfin

lemma tele_hasSum' (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n => gfun s (n + 1) - gfun s n) (-1) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hp := hasSum_p s hs
  have hp1 := hasSum_p1 s hs
  have hT : Summable (fun n => trapezoidTerm s n) :=
    (summable_of_bound (fun n s => trapezoidTerm s n) 1 s (by linarith)
      (fun n => by rw [one_mul]; exact trap_norm s (by linarith) n)).of_norm
  have ht_sum : Summable (fun n => gfun s (n + 1) - gfun s n) := by
    have := (((hp.summable.add hp1.summable).div_const 2).sub hT).mul_left (1 - s)
    exact this.congr fun n => (tele_eq s hs1 n).symm
  have ht := tele_hasSum (gfun s) (g_tendsto s hs) ht_sum
  have hg0 : gfun s 0 = 1 := by simp only [gfun, Nat.cast_zero, zero_add, one_cpow]
  rw [hg0] at ht
  exact ht

lemma sym_closed (s : ℂ) (hs1 : s ≠ 1) (n : ℕ) : symmetricTerm s n =
    (s - 1) * (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 3) ^ (-s)) + (gfun s (n + 2) - gfun s n) := by
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [sym_eq s hs1 n]
  simp only [S2, gfun]
  have e : (((n + 2 : ℕ) : ℂ) + 1) = (n : ℂ) + 3 := by push_cast; ring
  rw [e]
  have key : ∀ Y : ℂ, (s - 1) * (Y / (1 - s)) = -Y := by
    intro Y; rw [show s - 1 = -(1 - s) by ring, neg_mul, mul_div_cancel₀ _ hs']
  linear_combination (-1 : ℂ) * key (((n : ℂ) + 3) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s))

lemma sym_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n => symmetricTerm s n)
      (2 * (s - 1) * riemannZeta s - s - (s + 1) / (2 : ℂ) ^ s) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hp := hasSum_p s hs
  have hp2 : HasSum (fun n : ℕ => ((n : ℂ) + 3) ^ (-s)) (riemannZeta s - (1 + (2 : ℂ) ^ (-s))) := by
    have := (hasSum_nat_add_iff' 2).mpr hp
    have e : (fun n : ℕ => (((n + 2 : ℕ) : ℂ) + 1) ^ (-s)) = (fun n : ℕ => ((n : ℂ) + 3) ^ (-s)) := by
      funext n; push_cast; ring_nf
    have e2 : ∑ i ∈ Finset.range 2, ((i : ℂ) + 1) ^ (-s) = 1 + (2 : ℂ) ^ (-s) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [e2, e] at this
    exact this
  have ht := tele_hasSum' s hs
  have ht1 := (hasSum_nat_add_iff' 1).mpr ht
  have e3 : ∑ i ∈ Finset.range 1, (gfun s (i + 1) - gfun s i) = (2 : ℂ) ^ (1 - s) - 1 := by
    simp only [Finset.range_one, Finset.sum_singleton, gfun]; norm_num
  rw [e3] at ht1
  have hsum2 := ht1.add ht
  have hfin := ((hp.add hp2).mul_left (s - 1)).add hsum2
  have hfun : (fun n : ℕ => (s - 1) * (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 3) ^ (-s)) +
      ((gfun s (n + 1 + 1) - gfun s (n + 1)) + (gfun s (n + 1) - gfun s n))) =
      (fun n : ℕ => symmetricTerm s n) := by
    funext n; rw [sym_closed s hs1 n]; ring
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, cpow_add _ _ two_ne_zero, cpow_one]
  have h3 : (s + 1) / (2 : ℂ) ^ s = (s + 1) * (2 : ℂ) ^ (-s) := by
    rw [cpow_neg, div_eq_mul_inv]
  have hval : (s - 1) * (riemannZeta s + (riemannZeta s - (1 + (2 : ℂ) ^ (-s)))) +
      ((-1 - ((2 : ℂ) ^ (1 - s) - 1)) + -1) =
      2 * (s - 1) * riemannZeta s - s - (s + 1) / (2 : ℂ) ^ s := by
    rw [h2, h3]; ring
  rw [hfun, hval] at hfin
  exact hfin

lemma U_preconn : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) := by
  have cA : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have cB : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cC : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have cD : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAB := cA.union ((2 : ℂ) + Complex.I) (by norm_num) (by norm_num) cB
  have hABC := hAB.union ((2 : ℂ) - Complex.I) (Or.inl (by norm_num)) (by norm_num) cC
  have hABCD := hABC.union Complex.I (Or.inl (Or.inr (by norm_num))) (by norm_num) cD
  convert hABCD using 1
  ext s
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hre : 1 < s.re
    · exact Or.inl (Or.inl (Or.inl hre))
    · rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨h1, him⟩)
      · refine Or.inr ⟨h1, ?_⟩
        rcases lt_or_eq_of_le (not_lt.mp hre) with h | h
        · exact h
        · exact absurd (Complex.ext (by simpa using h) (by simpa using him)) h2
      · exact Or.inl (Or.inl (Or.inr ⟨h1, him⟩))
  · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · refine ⟨by linarith, ?_⟩; rintro rfl; simp at h
    · refine ⟨h1, ?_⟩; rintro rfl; simp at h2
    · refine ⟨h1, ?_⟩; rintro rfl; simp at h2
    · refine ⟨h1, ?_⟩; rintro rfl; simp at h2

lemma ident (U : Set ℂ) (hU : IsOpen U) (hpc : IsPreconnected U) (h1 : ∀ s ∈ U, s ≠ 1)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) (z0 : ℂ) (hz0 : z0 ∈ U) (V : Set ℂ)
    (hV : V ∈ 𝓝 z0) (heq : ∀ s ∈ V, riemannZeta s = g s) : ∀ s ∈ U, riemannZeta s = g s := by
  have hz : DifferentiableOn ℂ riemannZeta U := fun s hs =>
    (differentiableAt_riemannZeta (h1 s hs)).differentiableWithinAt
  have := (hz.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hpc hz0
    (Filter.eventuallyEq_of_mem hV heq)
  exact fun s hs => this hs

lemma U_open : IsOpen ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

lemma V_nhds : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)

lemma two_mem_U : (2 : ℂ) ∈ ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) := by
  refine ⟨by norm_num, ?_⟩
  simp only [mem_compl_iff, mem_singleton_iff]; norm_num

lemma partA_T (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trapezoidTerm s n := by
  set U := ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) with hU
  have hT : DifferentiableOn ℂ (fun s => ∑' n : ℕ, trapezoidTerm s n) U :=
    diffOn_tsum_bound (fun n s => trapezoidTerm s n) U U_open (fun s hs => hs.1)
      (fun n => (trap_diff n).mono (fun s hs => hs.2)) 1 zero_le_one
      (fun n s hs => by rw [one_mul]; exact trap_norm s hs.1 n)
  have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / (s - 1)) U := by
    intro s hs
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact this))
  have hg : DifferentiableOn ℂ (fun s => 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trapezoidTerm s n) U :=
    (hinv.add (differentiableOn_const _)).add hT
  refine ident U U_open U_preconn (fun s hs => hs.2) _ hg 2 two_mem_U _ V_nhds ?_ s ⟨hs, hs1⟩
  intro s hs
  rw [(T_hasSum s hs).tsum_eq]; ring

lemma partA_sym (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (s + (s + 1) / (2 : ℂ) ^ s + ∑' n : ℕ, symmetricTerm s n) / (2 * (s - 1)) := by
  set U := ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) with hU
  have hT : DifferentiableOn ℂ (fun s => ∑' n : ℕ, symmetricTerm s n) U :=
    diffOn_tsum_bound (fun n s => symmetricTerm s n) U U_open (fun s hs => hs.1)
      (fun n => (sym_diff n).differentiableOn) 4 (by norm_num)
      (fun n s hs => sym_norm s hs.1 hs.2 n)
  have hg : DifferentiableOn ℂ
      (fun s => (s + (s + 1) / (2 : ℂ) ^ s + ∑' n : ℕ, symmetricTerm s n) / (2 * (s - 1))) U := by
    intro s hs
    have h0 : 2 * (s - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hs.2)
    have h2 : (2 : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; norm_num
    have d2 : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl two_ne_zero)
    have dT : DifferentiableAt ℂ (fun s => ∑' n : ℕ, symmetricTerm s n) s :=
      hT.differentiableAt (U_open.mem_nhds hs)
    exact ((((differentiableAt_id).add ((differentiableAt_id.add_const 1).div d2 h2)).add dT).div
      (by fun_prop) h0).differentiableWithinAt
  refine ident U U_open U_preconn (fun s hs => hs.2) _ hg 2 two_mem_U _ V_nhds ?_ s ⟨hs, hs1⟩
  intro s hs
  have hs' : 1 < s.re := hs
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs'; exact lt_irrefl _ hs'
  have h0 : 2 * (s - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hs1)
  rw [(sym_hasSum s hs).tsum_eq]
  field_simp
  ring

lemma hasse_identity_V (s : ℂ) (hs : s ∈ {s : ℂ | 2 < s.re}) :
    riemannZeta s = (∑' n, hasseTerm s n) / (s - 1) := by
  have hs' : 2 < s.re := hs
  have hs1 : s - 1 ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, Complex.one_re] at hs'; linarith
  rw [hasse_identity s hs', mul_div_cancel_left₀ _ hs1]

lemma partB (s : ℂ) (hs1 : s ≠ 1) : riemannZeta s = (∑' n, hasseTerm s n) / (s - 1) := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have hg : DifferentiableOn ℂ (fun s => (∑' n, hasseTerm s n) / (s - 1)) {1}ᶜ := by
    intro s hs
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    exact ((hasse_diff s).div (by fun_prop) this).differentiableWithinAt
  have hV : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have h3 : (3 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp only [mem_compl_iff, mem_singleton_iff]; norm_num
  exact ident {1}ᶜ hU hpc (fun s hs => hs) _ hg 3 h3 _ hV hasse_identity_V s hs1

end OMA.Aux192124

theorem OMA.solution : type_of% @OMA.S_mo_192124.main := by
  refine ⟨fun s hs hs1 => ⟨?_, ?_, ?_, ?_⟩, fun s hs1 => ⟨?_, ?_⟩⟩
  · exact OMA.Aux192124.summable_of_bound (fun n s => OMA.S_mo_192124.symmetricTerm s n) 4 s hs
      (fun n => OMA.Aux192124.sym_norm s hs hs1 n)
  · exact OMA.Aux192124.summable_of_bound (fun n s => OMA.S_mo_192124.trapezoidTerm s n) 1 s hs
      (fun n => by rw [one_mul]; exact OMA.Aux192124.trap_norm s hs n)
  · exact OMA.Aux192124.partA_sym s hs hs1
  · exact OMA.Aux192124.partA_T s hs hs1
  · exact OMA.Aux192124.hasse_summable s
  · exact OMA.Aux192124.partB s hs1
