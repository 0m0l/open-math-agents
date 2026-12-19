import OMAStatements.S_oeis_a362810
import Mathlib

namespace GammaGrowth
open Real Set MeasureTheory ProbabilityTheory Filter OMA.S_oeis_a362810
open scoped Topology ENNReal

noncomputable def density (t : ℝ) := ENNReal.ofReal (exp (-t) / t)
noncomputable def μ := (volume.restrict (Ioi (0:ℝ))).withDensity density
lemma meas : Measurable density := by unfold density; fun_prop

variable {s : ℝ} (hs : 0 < s)
lemma weight (s t : ℝ) (ht : 0 < t) :
    (density t).toReal * exp (s * log t) = exp (-t) * t^(s-1) := by
  rw [density, ENNReal.toReal_ofReal (by positivity), rpow_sub_one ht.ne', rpow_def_of_pos ht,
    mul_comm s]; ring

include hs
lemma integ : s ∈ integrableExpSet log μ := by
  change Integrable _ ((volume.restrict (Ioi 0)).withDensity density)
  rw [integrable_withDensity_iff meas (by simp [density])]
  apply (GammaIntegral_convergent hs).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (weight s t ht).symm.trans (mul_comm _ _)

lemma interior_mem : s ∈ interior (integrableExpSet log μ) :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioi_mem_nhds hs) (fun _ ht => integ ht))

lemma mgf_eq : Gamma s = mgf log μ s := by
  rw [Gamma_eq_integral hs, mgf, μ, integral_withDensity_eq_integral_toReal_smul meas (by simp [density])]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (weight s t ht).symm

lemma deriv_eq (k : ℕ) : iteratedDeriv k Gamma s = ∫ t, (log t)^k * exp (s*log t) ∂μ := by
  have h : Gamma =ᶠ[𝓝 s] mgf log μ := mem_of_superset (Ioi_mem_nhds hs) (fun _ ht => mgf_eq ht)
  rw [h.iteratedDeriv_eq k, iteratedDeriv_mgf (interior_mem hs)]

omit hs
lemma lower (n : ℕ) : 0 ∈ lowerBounds ((iteratedDeriv (2*n) Gamma) '' Ioi 0) := by
  rintro _ ⟨s,hs,rfl⟩
  rw [deriv_eq hs]
  exact integral_nonneg fun t => mul_nonneg ((even_two_mul n).pow_nonneg _) (exp_pos _).le

lemma point (n : ℕ) (m y : ℝ) (hm : 0 ≤ m) :
    m^(2*n) * (y^(2*n) * exp ((m+1)*y)) ≤
      ((2*n).factorial:ℝ) * (exp y + exp ((2*m+1)*y)) := by
  have h := (div_le_iff₀ (by positivity)).mp
    (pow_div_factorial_le_exp (m*|y|) (by positivity) (2*n))
  rw [mul_pow,(even_two_mul n).pow_abs] at h
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [mul_comm (exp _), mul_assoc, ← exp_add]
  gcongr
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, show m*y+(m+1)*y = (2*m+1)*y by ring]
    linarith [exp_pos y, exp_pos ((2*m+1)*y)]
  · rw [abs_of_nonpos hy, show m*(-y)+(m+1)*y = y by ring]
    linarith [exp_pos y, exp_pos ((2*m+1)*y)]

lemma bound (n m : ℕ) :
    (m:ℝ)^(2*n) * (a n:ℝ) ≤ ((2*n).factorial:ℝ) * (1+((2*m).factorial:ℝ)) := by
  let x : ℝ := m+1
  let z : ℝ := ((2*m:ℕ):ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have ho : (0:ℝ) < 1 := by norm_num
  have i := integrable_of_mem_integrableExpSet (integ ho)
  have j := integrable_of_mem_integrableExpSet (integ hz)
  have h := integral_mono
    ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet (interior_mem hx) (2*n)).const_mul ((m:ℝ)^(2*n)))
    ((i.add j).const_mul ((2*n).factorial:ℝ))
    (fun t => by simpa [x,z] using point n m (log t) (by positivity))
  rw [integral_const_mul,integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add i j] at h
  change _ ≤ _ * (mgf log μ 1 + mgf log μ z) at h
  rw [← mgf_eq ho, ← mgf_eq hz, Gamma_one, Gamma_nat_eq_factorial] at h
  refine le_trans ?_ h
  gcongr
  rw [← deriv_eq hx]
  exact (Int.floor_le _).trans (csInf_le ⟨0,lower n⟩ ⟨x,hx,rfl⟩)

lemma majorant (n m b : ℕ) (hm : 0 < m) (hn : 2*n ≤ b*m) :
    (a n:ℝ) ≤ (b:ℝ)^(2*n) * (1+((2*m).factorial:ℝ)) := by
  have hf : ((2*n).factorial:ℝ) ≤ ((b:ℝ)*m)^(2*n) := by
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn _)
  apply le_of_mul_le_mul_left (a := (m:ℝ)^(2*n)) _ (by positivity)
  simpa only [mul_pow, mul_left_comm, mul_assoc, mul_comm] using
    (bound n m).trans (mul_le_mul_of_nonneg_right hf (by positivity))

lemma fac (k c : ℕ) : k.factorial^c ≤ (k*c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (k*c) k))

lemma nonneg (n : ℕ) : 0 ≤ a n :=
  Int.floor_nonneg.mpr (le_csInf ⟨_,1,by norm_num,rfl⟩ (lower n))

lemma eventual (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (a n:ℝ)^c ≤ (n.factorial:ℝ)^2 := by
  let b := 8*c
  let U := 2*(b:ℝ)^2
  filter_upwards [(FloorSemiring.tendsto_pow_div_factorial_atTop (U^c)).eventually_lt_const
    (by norm_num : (0:ℝ)<1), eventually_ge_atTop (4*c)] with n h hn
  have hpow : (U^c)^n ≤ (n.factorial:ℝ) := by simpa using ((div_lt_iff₀ (by positivity)).mp h).le
  let m := n/(4*c)+1
  have hd : n < 4*c*m := Nat.lt_mul_div_succ _ (by positivity)
  have hs : 2*m*c ≤ n := by
    dsimp [m]; nlinarith [Nat.div_mul_le_self n (4*c)]
  have hf : 1 ≤ ((2*m).factorial:ℝ) := by exact_mod_cast (2*m).factorial_pos
  have ht : (2:ℝ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega)
  have hb : (a n:ℝ) ≤ U^n * ((2*m).factorial:ℝ) := by
    apply (majorant n m b (Nat.succ_pos _) (by dsimp [b]; nlinarith)).trans
    dsimp [U]; rw [mul_pow,← pow_mul]
    calc
      _ ≤ (b:ℝ)^(2*n) * (2^n * ((2*m).factorial:ℝ)) := by
        gcongr; nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (2*m).factorial)]
      _ = _ := by ring
  have hf' : ((2*m).factorial:ℝ)^c ≤ (n.factorial:ℝ) := by
    exact_mod_cast (fac (2*m) c).trans (Nat.factorial_le hs)
  have H := pow_le_pow_left₀ (by exact_mod_cast nonneg n) hb c
  rw [mul_pow,pow_right_comm] at H
  rw [sq]
  exact H.trans (mul_le_mul hpow hf' (by positivity) (by positivity))

end GammaGrowth

open GammaGrowth Real Filter OMA.S_oeis_a362810
theorem OMA.solution : type_of% @OMA.S_oeis_a362810.main := by
  refine ⟨0, by norm_num, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨c,hc⟩ := exists_nat_gt (2/ε)
  have hcR := lt_trans (by positivity : (0:ℝ)<2/ε) hc
  filter_upwards [eventual c (by exact_mod_cast hcR),eventually_ge_atTop 2] with n hn hn₂
  have hf : 0 < log (n.factorial:ℝ) := log_pos (by exact_mod_cast Nat.one_lt_factorial.mpr hn₂)
  have ha := nonneg n
  by_cases hz : a n = 0
  · simpa [hz] using hε
  have hp : (0:ℝ)<a n := by exact_mod_cast (show 0<a n by omega)
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ a n by omega) : 1 ≤ (a n:ℝ))
  have h := log_le_log (pow_pos hp c) hn
  rw [log_pow,log_pow] at h
  change dist (_ / _) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hl hf.le),div_lt_iff₀ hf]
  apply lt_of_mul_lt_mul_left (a := (c:ℝ)) _ hcR.le
  have := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hc) hf
  push_cast at h
  nlinarith
