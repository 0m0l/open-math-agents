import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
import Mathlib

/-!
# Finite weighted approximation by periodic remainders

At a zero in the right half-strip the differences of consecutive inverse
powers annihilate every periodic remainder k/d - floor(k/d). Summation by
parts at common multiples proves this from a single power-sum limit.
A derivative estimate makes the differences a bounded test for the
weighted square error, whereas their pairing with the constant is one.
The approximation test below uses a finite cutoff with an explicit tail
charge. It contains no complex parameter or infinite sum.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R3

open Finset Filter Complex
open scoped Topology

noncomputable section

/-- Regularized power sums in the open half-strip. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
    Tendsto (fun N : ℕ => (∑ j ∈ range N, ((j : ℂ) + 1) ^ (-s)) -
      (N : ℂ) * (N : ℂ) ^ (-s) / (1 - s)) atTop (𝓝 (riemannZeta s))

/-- A finite certificate with a penalty for the untested tail. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (D : Finset ℕ) (a : ℕ → ℝ) (M : ℕ),
    (∀ d ∈ D, 0 < d) ∧
    (∑ j ∈ range M, ((1 - ∑ d ∈ D, a d *
      (((j+1 : ℕ) : ℝ) / d - (((j+1) / d : ℕ) : ℝ))) / (j+1 : ℝ)) ^ 2) +
    2 * (1 + ∑ d ∈ D, |a d|) ^ 2 / (M+1 : ℝ) < ε

section
variable (rem : ℕ → ℕ → ℝ) (w diff regularized : ℂ → ℕ → ℂ)
  (err : Finset ℕ → (ℕ → ℝ) → ℕ → ℝ) (test : ℂ → (ℕ → ℝ) → ℕ → ℂ)
  (hrem : ∀ d k, rem d k = (k : ℝ) / d - ((k / d : ℕ) : ℝ))
  (hpow : ∀ s k, w s k = (k : ℂ) ^ (-s))
  (hdiff : ∀ s k, diff s k = w s k - w s (k+1))
  (hreg : ∀ s N, regularized s N =
    (∑ j ∈ range N, w s (j+1)) - (N : ℂ) * w s N / (1-s))
  (herr : ∀ D a k, err D a k = 1 - ∑ d ∈ D, a d * rem d k)
  (htest : ∀ s e N, test s e N = ∑ j ∈ range N, (e (j+1) : ℂ) * diff s (j+1))

include hrem hpow hdiff in
lemma pairing (s : ℂ) (d : ℕ) (N : ℕ) :
    (∑ j ∈ range N, (rem d (j+1) : ℂ) * diff s (j+1)) =
      (∑ j ∈ range N, w s (j+1)) / d -
      w s d * (∑ j ∈ range (N / d), w s (j+1)) - rem d N * w s (N+1) := by
  induction N with
  | zero => simp [hrem]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [hdiff, hrem]
    rw [Nat.succ_div]
    split_ifs with h
    · rw [sum_range_succ]
      have hw : w s d * w s (N / d + 1) = w s (N+1) := by
        have he : d * (N / d + 1) = N+1 := by
          simpa only [Nat.succ_div, if_pos h] using Nat.mul_div_cancel' h
        simp only [hpow]
        rw [← natCast_mul_natCast_cpow, ← Nat.cast_mul, he]
      push_cast
      linear_combination hw
    · simp only [Nat.add_zero]
      push_cast
      ring

include hrem hpow hdiff hreg in
lemma block_pairing (s : ℂ) (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : d ∣ N) :
    (∑ j ∈ range N, (rem d (j+1) : ℂ) * diff s (j+1)) =
      regularized s N / d - w s d * regularized s (N / d) := by
  obtain ⟨m, rfl⟩ := hN
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hw : w s (d*m) = w s d * w s m := by
    simp only [hpow, Nat.cast_mul, natCast_mul_natCast_cpow]
  rw [pairing rem w diff hrem hpow hdiff s d, Nat.mul_div_cancel_left m hd]
  have hr : rem d (d*m) = 0 := by
    rw [hrem]
    rw [Nat.mul_div_cancel_left m hd, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
    simp
  rw [hr, ofReal_zero, zero_mul, sub_zero]
  simp only [hreg]
  rw [hw, Nat.cast_mul]
  simp only [div_eq_mul_inv]
  field_simp
  ring

include hpow hdiff in
lemma diff_bound (s : ℂ) (hs : 1 / 2 < s.re) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * ‖diff s k‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re) := by
  have hk' : 0 < (k : ℝ) := by positivity
  let f := fun x : ℝ => (x : ℂ) ^ (-s)
  let g := fun x : ℝ => -s * (x : ℂ) ^ (-s-1)
  have der : ∀ x ∈ Set.Icc (k : ℝ) (k+1), HasDerivWithinAt f (g x) (Set.Icc (k : ℝ) (k+1)) x := by
    intro x hx
    have h := ((hasDerivAt_id' (x : ℂ)).cpow_const (c := -s)
      (ofReal_mem_slitPlane.mpr (hk'.trans_le hx.1))).comp_ofReal
    simpa only [mul_one, f, g] using h.hasDerivWithinAt (s := Set.Icc (k : ℝ) (k+1))
  have bound : ∀ x ∈ Set.Icc (k : ℝ) (k+1), ‖g x‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re-1) := by
    intro x hx
    simp only [g, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (hk'.trans_le hx.1),
      sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk' hx.1 (by linarith))
      (norm_nonneg _)
  have he := (convex_Icc (k : ℝ) (k+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    der bound (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  simp only [f, ofReal_add, ofReal_natCast, ofReal_one, sub_add_cancel_left,
    norm_neg, norm_one, mul_one] at he
  have hdiff : ‖diff s k‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re-1) := by
    simpa [hdiff, hpow] using he
  apply (mul_le_mul_of_nonneg_left hdiff hk'.le).trans
  rw [Real.rpow_sub_one hk'.ne']
  exact le_of_eq (by field_simp)

include hrem herr in
lemma error_size (D : Finset ℕ) (a : ℕ → ℝ) (pos : ∀ d ∈ D, 0 < d) (k : ℕ) :
    |err D a k| ≤ 1 + ∑ d ∈ D, |a d| := by
  rw [herr]
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  gcongr
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have hp := pos d hd
  have hq : (k / d : ℕ) * (d : ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k d
  have hr : (k : ℝ) < ((k / d : ℕ) + 1 : ℝ) * d := by
    have t : k < (k / d + 1) * d := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hp
    exact_mod_cast t
  have hdp : 0 < (d : ℝ) := by positivity
  have lo := (le_div_iff₀ hdp).mpr hq
  have hi := (div_lt_iff₀ hdp).mpr hr
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by rw [hrem]; constructor <;> linarith))

include hrem herr in
lemma error_tail (D : Finset ℕ) (a : ℕ → ℝ) (pos : ∀ d ∈ D, 0 < d) (M N : ℕ)
    (hm : M ≤ N) :
    (∑ j ∈ range N, (err D a (j+1) / (j+1 : ℝ)) ^ 2) ≤
      (∑ j ∈ range M, (err D a (j+1) / (j+1 : ℝ)) ^ 2) +
      2 * (1 + ∑ d ∈ D, |a d|) ^ 2 / (M+1 : ℝ) := by
  let B := 1 + ∑ d ∈ D, |a d|
  let charge := fun n : ℕ => 2 * B ^ 2 / (n+1 : ℝ)
  suffices h : (∑ j ∈ range N, (err D a (j+1) / (j+1 : ℝ)) ^ 2) + charge N ≤
      (∑ j ∈ range M, (err D a (j+1) / (j+1 : ℝ)) ^ 2) + charge M by
    exact (le_add_of_nonneg_right (show 0 ≤ charge N by unfold charge; positivity)).trans h
  induction N, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [sum_range_succ, add_assoc]
    refine le_trans (add_le_add le_rfl ?_) ih
    have he : err D a (n+1) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (error_size rem err hrem herr D a pos _) 2
    unfold charge
    push_cast
    rw [div_pow]
    apply le_trans (add_le_add (div_le_div_of_nonneg_right he (by positivity)) le_rfl)
    field_simp
    nlinarith [mul_nonneg (sq_nonneg B) (Nat.cast_nonneg (α := ℝ) n)]

include hpow hdiff in
lemma dual_bound (s : ℂ) (hs : 1 / 2 < s.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ j ∈ range N, ((j+1 : ℝ) * ‖diff s (j+1)‖) ^ 2) ≤ C := by
  let p := -s.re * 2
  have sm : Summable (fun j : ℕ => ((j+1 : ℕ) : ℝ) ^ p) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by unfold p; linarith))
  let f := fun j : ℕ => ‖s‖ ^ 2 * ((j+1 : ℕ) : ℝ) ^ p
  have sf : Summable f := sm.mul_left _
  refine ⟨1 + ∑' j, f j, by unfold f; positivity, fun N => ?_⟩
  refine le_trans ?_ ((sf.sum_le_tsum (range N) (fun i _ => by unfold f; positivity)).trans
    (le_add_of_nonneg_left zero_le_one))
  apply sum_le_sum
  intro j _
  rw [← Nat.cast_add_one]
  apply le_trans (pow_le_pow_left₀ (by positivity) (diff_bound w diff hpow hdiff s hs (j+1) (by omega)) 2)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  simp [f, p]

include htest in
lemma test_bound (s : ℂ) (e : ℕ → ℝ) (N : ℕ) :
    ‖test s e N‖ ^ 2 ≤ (∑ j ∈ range N, (e (j+1) / (j+1 : ℝ)) ^ 2) *
      (∑ j ∈ range N, ((j+1 : ℝ) * ‖diff s (j+1)‖) ^ 2) := by
  let u := fun j : ℕ => |e (j+1) / (j+1 : ℝ)|
  let v := fun j : ℕ => (j+1 : ℝ) * ‖diff s (j+1)‖
  have h : ‖test s e N‖ ≤ ∑ j ∈ range N, u j * v j := by
    rw [htest]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl ?_))
    intro j _
    unfold u v
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (j+1 : ℝ))]
    field_simp
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [u, v, sq_abs] using sum_mul_sq_le_sq_mul_sq (range N) u v

include hpow hdiff herr htest in
lemma test_split (s : ℂ) (D : Finset ℕ) (a : ℕ → ℝ) (N : ℕ) :
    test s (err D a) N = 1 - w s (N+1) -
      ∑ d ∈ D, (a d : ℂ) * test s (rem d) N := by
  have h : (∑ j ∈ range N, diff s (j+1)) = 1 - w s (N+1) := by
    simpa [hdiff, hpow] using sum_range_sub' (fun j => w s (j+1)) N
  simp only [htest, herr]
  simp only [ofReal_sub, ofReal_one, ofReal_sum, ofReal_mul, sub_mul, one_mul,
    sum_sub_distrib, sum_mul, h]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

include hrem hpow hdiff hreg herr htest in
lemma test_limit (s : ℂ) (hs : 1 / 2 < s.re)
    (hz : Tendsto (regularized s) atTop (𝓝 0))
    (D : Finset ℕ) (a : ℕ → ℝ) (pos : ∀ d ∈ D, 0 < d) :
    Tendsto (fun n : ℕ => test s (err D a) n.factorial) atTop (𝓝 1) := by
  have fact : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have he (d : ℕ) (hd : d ∈ D) :
      Tendsto (fun n : ℕ => (a d : ℂ) * test s (rem d) n.factorial) atTop (𝓝 0) := by
    have hdp := pos d hd
    have quot : Tendsto (fun n : ℕ => n.factorial / d) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [fact.eventually (eventually_ge_atTop (b*d))] with n hn
      exact (Nat.le_div_iff_mul_le hdp).2 hn
    have h := (((hz.comp fact).div_const (d : ℂ)).sub
      ((hz.comp quot).const_mul (w s d))).const_mul (a d : ℂ)
    simp only [zero_div, mul_zero, sub_zero, Function.comp_def] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop d] with n hn
    rw [htest, block_pairing rem w diff regularized hrem hpow hdiff hreg s d hdp
      _ (Nat.dvd_factorial hdp hn)]
  have hsum := tendsto_finsetSum D he
  simp only [sum_const_zero] at hsum
  have hw : Tendsto (fun n : ℕ => w s (n.factorial+1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hcast : Tendsto (fun n : ℕ => ((n.factorial+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ _) fact)
    apply ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp hcast).congr
    intro n
    simp only [Function.comp_apply, hpow, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos
      (by positivity : 0 < ((n.factorial+1 : ℕ) : ℝ)), neg_re]
  simpa only [test_split rem w diff err test hpow hdiff herr htest, sub_zero] using
    ((tendsto_const_nhds (x := (1 : ℂ))).sub hw).sub hsum

end

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H2 := by
  intro sums approx s hs ht hz
  let rem := fun d k : ℕ => (k : ℝ) / d - ((k / d : ℕ) : ℝ)
  let w := fun (z : ℂ) (k : ℕ) => (k : ℂ) ^ (-z)
  let diff := fun (z : ℂ) (k : ℕ) => w z k - w z (k+1)
  let regularized := fun (z : ℂ) (N : ℕ) =>
    (∑ j ∈ range N, w z (j+1)) - (N : ℂ) * w z N / (1-z)
  let err := fun (D : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) => 1 - ∑ d ∈ D, a d * rem d k
  let test := fun (z : ℂ) (e : ℕ → ℝ) (N : ℕ) =>
    ∑ j ∈ range N, (e (j+1) : ℂ) * diff z (j+1)
  have hlim : Tendsto (regularized s) atTop (𝓝 0) := by
    unfold regularized
    simpa only [w, Nat.cast_add, Nat.cast_one, hz] using sums s hs ht
  obtain ⟨C, hc, bound⟩ := dual_bound w diff (fun _ _ => rfl) (fun _ _ => rfl) s hs
  obtain ⟨D, a, M, pos, hM⟩ := approx (1 / (2*C)) (by positivity)
  have hfinal := (test_limit rem w diff regularized err test
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) s hs hlim D a pos).norm.pow 2
  rw [norm_one, one_pow] at hfinal
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop M).and
    (hfinal.eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1)))).exists
  have hsmall := (error_tail rem err (fun _ _ => rfl) (fun _ _ _ => rfl) D a pos M n.factorial
    (hn.trans (Nat.self_le_factorial n))).trans_lt hM
  have upper := (test_bound diff test (fun _ _ _ => rfl) s (err D a) n.factorial).trans
    (mul_le_mul hsmall.le (bound n.factorial) (by positivity) (by positivity))
  rw [show 1 / (2*C) * C = (1 : ℝ)/2 by field_simp] at upper
  exact (not_lt_of_ge upper) hlarge

end

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R3
