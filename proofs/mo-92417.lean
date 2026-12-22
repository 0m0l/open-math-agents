import OMAStatements.S_mo_92417
import Mathlib

-- Problem: mo-92417
-- Upstream: https://mathoverflow.net/questions/92417
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_92417
open OMA.S_mo_92417 Real Filter

lemma lower (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1)
    (t k n : ℕ) (ht : 2 ≤ t) (hk : 0 < k) (hn : n = k * t) :
    f t ^ k * (exp (-(n : ℝ)) * ((n : ℝ) ^ n / n.factorial)) ≤ g f k n := by
  have pos (i : ℕ) : 0 ≤ convolution f k i :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hf _
  have bound (i : ℕ) : convolution f k i ≤ ((2 : ℝ) ^ k) ^ i := by
    unfold convolution
    calc
      _ ≤ ∑ _j : Fin k → Fin (i + 1), (1 : ℝ) := by
        refine le_trans (Finset.sum_le_sum fun j _ => Finset.prod_le_one (fun i _ => hf (j i).val) (fun i _ => hu (j i).val)) ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; norm_num)
      _ = ((i : ℝ) + 1) ^ k := by simp
      _ ≤ ((2 : ℝ) ^ i) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast Nat.lt_two_pow_self (n := i)
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
  let b := fun i : ℕ => convolution f k i * (exp (-(n : ℝ)) * ((n : ℝ) ^ i / i.factorial))
  have bp (i) : 0 ≤ b i := mul_nonneg (pos i) (by positivity)
  have bs : Summable b := by
    refine Summable.of_nonneg_of_le bp ?_ ((Real.summable_pow_div_factorial
      ((2 : ℝ) ^ k * n)).mul_left (exp (-(n : ℝ))))
    intro i
    dsimp [b]
    refine le_trans (mul_le_mul_of_nonneg_right (bound i) (by positivity)) ?_
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hcut : 2 * k ≤ n := by rw [hn, mul_comm 2]; gcongr
  have htn : t ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ hk
  let j : Fin k → Fin (n+1) := fun _ => ⟨t, by omega⟩
  have hconv : f t ^ k ≤ convolution f k n := by
    unfold convolution
    have hj : ∑ i, (j i).val = n := by simp [j, hn]
    simpa [j] using Finset.single_le_sum
      (f := fun z : Fin k → Fin (n+1) => ∏ i, f (z i).val)
      (fun _ _ => Finset.prod_nonneg fun _ _ => hf _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have h := ((summable_nat_add_iff (2*k)).mpr bs).le_tsum (n-2*k) (fun i _ => bp _)
  rw [Nat.sub_add_cancel hcut] at h
  exact le_trans (mul_le_mul_of_nonneg_right hconv (by positivity)) h

lemma poisson (n : ℕ) (hn : 0 < n) :
    -1 - log n ≤ log (exp (-(n : ℝ)) * ((n : ℝ) ^ n / n.factorial)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    cases n with
    | zero => omega
    | succ m => exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  have hh := Real.log_le_log (by positivity) h
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt (by positivity), log_mul (by norm_num) hn'.ne', log_pow,
    log_div hn'.ne' (by positivity), log_exp, log_div (by positivity) (by positivity),
    log_sqrt (by norm_num), log_exp] at hh
  rw [log_mul (by positivity) (by positivity), log_exp, log_div (by positivity) (by positivity),
    log_pow]
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  linarith

end OMA.Aux_mo_92417

open OMA.Aux_mo_92417 OMA.S_mo_92417 Real Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92417.main) := by
  intro H
  let w := fun n : ℕ => (n : ℝ) ^ (-(1 + (1/2 : ℝ)))
  have sw : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have wp (i) : 0 ≤ w i := by unfold w; positivity
  let S := ∑' i, w i
  have hS : 1 ≤ S := by simpa [w, S] using sw.le_tsum 1 (fun i _ => wp i)
  have sp : 0 < S := by linarith
  let f := fun i => w i / S
  have fp (i) : 0 ≤ f i := div_nonneg (wp i) sp.le
  have fs : HasSum f 1 := by
    have hs := sw.hasSum.div_const S
    rw [show (∑' i, w i) / S = 1 from div_self sp.ne'] at hs
    exact hs
  have fu (i) : f i ≤ 1 := by simpa only [fs.tsum_eq] using fs.summable.le_tsum i (fun j _ => fp j)
  obtain ⟨a,C,ha,hC,X,_,hb⟩ := (H f (1/2) (by norm_num) (by norm_num) fp
    (by simp only [f, w, Nat.cast_zero, zero_div, Real.zero_rpow (by norm_num : -(1 + (1/2 : ℝ)) ≠ 0)]) fs
    ⟨S⁻¹,S⁻¹,by positivity,by positivity,0,fun i _ => by simp [f,w,div_eq_mul_inv,mul_comm]⟩).2
  have tc : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tl := Real.tendsto_log_atTop.comp tc
  obtain ⟨t,ht,hX,h1,h2,h3,h4⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    ((tc.eventually (eventually_ge_atTop X)).and
    ((tl.eventually (eventually_ge_atTop 1)).and
    ((tl.eventually (eventually_ge_atTop (log C))).and
    ((tl.eventually (eventually_ge_atTop (log S))).and
    (tc.eventually (Real.isLittleO_log_id_atTop.def (show 0 < a / 10 by positivity)))))))).exists
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Nat.abs_cast] at h1 h2 h3 h4
  have ht' : 1 < (t : ℝ) := by exact_mod_cast ht
  have tp : 0 < (t : ℝ) := by linarith
  have hsmall : (↑(t^3 : ℕ) : ℝ) ^ (1/2 : ℝ) < (↑(t^2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]
    push_cast
    rw [← pow_mul]
    exact pow_lt_pow_right₀ ht' (by decide)
  have hx : X ≤ (↑(t^3 : ℕ) : ℝ) := by
    push_cast
    exact hX.trans (le_self_pow₀ ht'.le (by decide))
  have hl := lower f fp fu t (t^2) (t^3) ht (by positivity) (by ring)
  have hu := hl.trans (hb _ _ hx (by positivity) hsmall)
  have ft : 0 < f t := by unfold f w; positivity
  have hh := Real.log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul hC.ne' (by positivity),
    log_exp] at hh
  have he := (add_le_add_right (poisson (t^3) (by positivity))
    ((↑(t^2 : ℕ) : ℝ) * log (f t))).trans hh
  unfold f w at he
  rw [log_div (by positivity) sp.ne', log_rpow tp] at he
  push_cast at he
  rw [log_pow] at he
  have h5 : log t ≤ (t : ℝ)^2 * log t :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ ht'.le)
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (t : ℝ)),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) (sq_nonneg (t : ℝ))]
