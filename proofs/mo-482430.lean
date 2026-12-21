import OMAStatements.S_mo_482430
import Mathlib

open Filter Finset Real
open OMA.S_mo_482430

private lemma facEst : ∀ᶠ r : ℕ in atTop, (r.factorial : ℝ) ≤ r * ((r:ℝ) / exp 1)^r := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.eventually_lt_const (show √Real.pi < 3 by have := Real.pi_lt_four; nlinarith [Real.sq_sqrt (le_of_lt Real.pi_pos), Real.sqrt_nonneg Real.pi])
  filter_upwards [h, eventually_ge_atTop 20] with r hr hh
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  change (r.factorial:ℝ) / _ < 3 at hr
  rw [div_lt_iff₀ (by positivity)] at hr
  have hh' : (20:ℝ) ≤ r := by exact_mod_cast hh
  have hs : 3 * √(2*(r:ℝ)) ≤ r := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*(r:ℝ)), sq_nonneg ((r:ℝ)-10), mul_nonneg (sub_nonneg.mpr hh') hp.le, Real.sqrt_nonneg (2*(r:ℝ))]
  exact hr.le.trans (by rw [← mul_assoc]; gcongr)

private lemma shifted (r j : ℕ) (hj : j ≤ r) : ((r+j).factorial:ℝ) ≤ (r.factorial:ℝ) * (2*(r:ℝ))^j := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul]; gcongr
  exact_mod_cast (Nat.ascFactorial_le_pow_add r j).trans (Nat.pow_le_pow_left (by omega : r+j ≤ 2*r) j)

set_option maxHeartbeats 1600000 in
private lemma termEst (n r : ℕ) (hn : (0:ℝ)<n) (hr : 8 ≤ r) (hc : r+2 < ⌈cutoff n⌉₊) (hf : (r.factorial:ℝ) ≤ r*((r:ℝ)/exp 1)^r) (hl : (r:ℝ)/exp 2 ≤ log n) :
  (r:ℝ)^11 * exp (r:ℝ) ≤ 2^10 * (exp 2)^8 * ((n:ℝ)^8 * total n) := by
  let k := r+2
  let s := r+8
  have hkr : r^2 ≤ k*r+1-s := by change r^2 ≤ (r+2)*r+1-(r+8); rw [Nat.add_mul, sq]; omega
  have hsr : s ≤ k*r := by dsimp [s,k]; rw [Nat.add_mul]; nlinarith
  have hch : ((r:ℝ)^2)^s ≤ (s.factorial:ℝ) * ((k*r).choose s:ℝ) := by exact_mod_cast ((Nat.pow_le_pow_left hkr s).trans (Nat.pow_sub_le_descFactorial _ _)).trans_eq (Nat.descFactorial_eq_factorial_mul_choose _ _)
  have hp : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  have hlog := Real.log_natCast_nonneg n
  have ht : (n:ℝ)^(k+r) / ((k.factorial:ℝ)*r.factorial) * (((k*r).choose s:ℝ)*(log n / n)^s) / (n:ℝ)^k ≤ total n := by
    unfold total
    apply le_trans _ (single_le_sum (by intros; positivity) (mem_range.mpr (show r < _ by omega)))
    apply le_trans _ (single_le_sum (by intros; positivity) (mem_Ico.mpr (show r+1 ≤ k ∧ k < _ from ⟨by dsimp [k]; omega,hc⟩)))
    gcongr
    exact single_le_sum (f := fun i => ((k*r).choose i:ℝ)*(log n / n)^i) (by intros; positivity) (mem_Icc.mpr ⟨le_rfl,hsr⟩)
  have hk := shifted r 2 (by omega)
  have hs := shifted r 8 hr
  have hprod : ((k.factorial:ℝ)*r.factorial)*s.factorial ≤ (r*((r:ℝ)/exp 1)^r)^3 * (2*r)^10 := by
    calc _ ≤ (((r.factorial:ℝ)*(2*r)^2)*r.factorial)*((r.factorial:ℝ)*(2*r)^8) := by gcongr
         _ = (r.factorial:ℝ)^3*(2*r)^10 := by ring
         _ ≤ _ := by gcongr
  have hT : 0 ≤ total n := by unfold total; positivity
  have h1 : ((r:ℝ)^2)^s * ((r:ℝ)/exp 2)^s ≤ ((k.factorial:ℝ)*r.factorial)*s.factorial*((n:ℝ)^8*total n) := by
    calc _ ≤ ((s.factorial:ℝ)*((k*r).choose s:ℝ))*(log n)^s := by gcongr
         _ ≤ _ := by
           rw [pow_add, div_pow, show s = r+8 from rfl, pow_add (n:ℝ) r 8] at ht
           field_simp at ht
           change ((k*r).choose s:ℝ)*(log n)^s ≤ _ at ht
           nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (s.factorial:ℝ) by positivity)]
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
  rw [show exp 2 = exp 1 ^2 by rw [← Real.exp_nat_mul]; norm_num] at *
  rw [← show exp 1 ^r = exp (r:ℝ) by rw [← exp_nat_mul]; simp]
  dsimp [s] at h2
  simp only [pow_add, div_pow, mul_pow, ← pow_mul] at h2 ⊢
  field_simp at h2
  apply le_of_mul_le_mul_left (a := (r:ℝ)^5*((r:ℝ)^r)^3*(exp 1^r)^2) _ (by positivity)
  convert h2 using 1 <;> first | rfl | (try simp only [Nat.mul_comm 2 r, pow_mul]); ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := by
  intro h
  obtain ⟨C,hC,hB⟩ := h.exists_pos
  let R := fun n : ℕ => ⌊exp 2 * log n⌋₊
  have hL : Tendsto (fun n:ℕ => log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto R atTop atTop := tendsto_nat_floor_atTop.comp (hL.const_mul_atTop (exp_pos 2))
  have hX := (Real.tendsto_exp_div_pow_atTop 3).comp hL
  obtain ⟨n,hn,hf,hr,hl,hx,hb,hlarge⟩ := ((eventually_ge_atTop (1:ℕ)).and ((hR.eventually facEst).and ((hR.eventually_ge_atTop 8).and ((hL.eventually_ge_atTop (exp 1+2)).and ((hX.eventually_ge_atTop (exp 2+2)).and (hB.bound.and (hR.eventually_ge_atTop ⌈2^10*(exp 2)^8*C*exp 1+1⌉₊))))))).exists
  change exp 1+2 ≤ log n at hl
  have hlogpos : 0 < log n := by linarith [exp_pos 1]
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hflo := Nat.floor_le (mul_nonneg (exp_pos 2).le (log_natCast_nonneg n)); have hceil := Nat.lt_floor_add_one (exp 2*log n)
  change (R n:ℝ) ≤ _ at hflo; change _ < (R n:ℝ)+1 at hceil
  change exp 2+2 ≤ exp (log n)/(log n)^3 at hx
  rw [exp_log hn', le_div_iff₀ (by positivity : 0 < (log n)^3)] at hx
  have hlog : 1 ≤ log ((log n)^2) := by rw [← Real.log_exp 1]; apply Real.log_le_log (exp_pos _); nlinarith [exp_pos 1]
  have hc : R n+2 < ⌈cutoff n⌉₊ := by rw [Nat.lt_ceil,cutoff,lt_div_iff₀ (by positivity)]; push_cast; nlinarith [mul_le_mul_of_nonneg_right hflo (sq_nonneg (log n)),mul_le_mul_of_nonneg_left hlog hn'.le, mul_nonneg (sq_nonneg (log n)) (show 0 ≤ log n-2 by linarith [exp_pos 1])]
  have hh := termEst n (R n) hn' hr hc hf ((div_le_iff₀ (exp_pos _)).mpr (by linarith))
  have hT : 0 ≤ total n := by unfold total; positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg hT, abs_of_pos (Real.rpow_pos_of_pos hn' _)] at hb
  have he : (n:ℝ)^8 * (n:ℝ)^(exp 2-8) ≤ exp (R n:ℝ)*exp 1 := by rw [← Real.rpow_natCast (n:ℝ) 8, ← Real.rpow_add hn', Real.rpow_def_of_pos hn', ← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have hg := (Nat.le_ceil (2^10*(exp 2)^8*C*exp 1+1)).trans (Nat.cast_le.mpr hlarge)
  have hpow : (R n:ℝ) ≤ (R n:ℝ)^11 := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ R n)) (by decide)
  nlinarith only [hh, mul_le_mul_of_nonneg_left hb (show 0 ≤ 2^10*(exp 2)^8*(n:ℝ)^8 by positivity), mul_le_mul_of_nonneg_left he (show 0 ≤ 2^10*(exp 2)^8*C by positivity), mul_le_mul_of_nonneg_right hpow (exp_pos (R n:ℝ)).le, mul_lt_mul_of_pos_right (show 2^10*(exp 2)^8*C*exp 1 < (R n:ℝ) by linarith) (exp_pos (R n:ℝ))]
