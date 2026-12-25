import OMAStatements.S_mo_365186
import Mathlib

open OMA.S_mo_365186

private lemma integral_cos_sq_m_pi (m : ℕ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..1, (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2) = 1 / 2 := by
  have hm0 : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) Real.pi_ne_zero
  let F : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * (m : ℝ) * Real.pi * t) / (4 * (m : ℝ) * Real.pi)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.cos ((m : ℝ) * Real.pi * t)) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id' t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * (m : ℝ) * Real.pi * s) / (4 * (m : ℝ) * Real.pi))
        (Real.cos (2 * (m : ℝ) * Real.pi * t) / 2) t := by
      have hin : HasDerivAt (fun s : ℝ => 2 * (m : ℝ) * Real.pi * s) (2 * (m : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * (m : ℝ) * Real.pi)
      have h := hin.sin.div_const (4 * (m : ℝ) * Real.pi)
      have hv : Real.cos (2 * (m : ℝ) * Real.pi * t) * (2 * (m : ℝ) * Real.pi) / (4 * (m : ℝ) * Real.pi) =
          Real.cos (2 * (m : ℝ) * Real.pi * t) / 2 := by field_simp [hm0]; ring
      rwa [hv] at h
    have hs := h1.add h2
    have hcos : 1 / 2 + Real.cos (2 * (m : ℝ) * Real.pi * t) / 2 =
        (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 := by
      have h := Real.cos_two_mul ((m : ℝ) * Real.pi * t)
      rw [show 2 * ((m : ℝ) * Real.pi * t) = 2 * (m : ℝ) * Real.pi * t by ring] at h
      linarith
    rwa [hcos] at hs
  have hint : IntervalIntegrable (fun t => (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2)
      MeasureTheory.volume 0 1 :=
    (Continuous.pow (Real.continuous_cos.comp (continuous_const.mul continuous_id)) 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  have hsin : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (m : ℝ) * Real.pi = (2 * m : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  simp [hsin]

private lemma integral_sin_sq_m_pi (m : ℕ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..1, (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2) = 1 / 2 := by
  have hc := integral_cos_sq_m_pi m hm
  have hadd : (∫ t in (0 : ℝ)..1, (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2) +
      (∫ t in (0 : ℝ)..1, (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2) = 1 := by
    have hi1 : IntervalIntegrable (fun t => (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2)
        MeasureTheory.volume 0 1 :=
      (Continuous.pow (Real.continuous_sin.comp (continuous_const.mul continuous_id)) 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2)
        MeasureTheory.volume 0 1 :=
      (Continuous.pow (Real.continuous_cos.comp (continuous_const.mul continuous_id)) 2).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hi1 hi2]
    have h1 : ∀ t : ℝ, (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2 + (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 = 1 :=
      fun t => Real.sin_sq_add_cos_sq _
    simp_rw [h1]; simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_365186.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Great semicircle family S^{n-1} joining poles of S^n
    intro n v w hv
    have hspeed : ∀ t : ℝ,
        sqNorm (fun i => deriv (fun s => (greatSemi v s).1 i) t) +
          (deriv (fun s => (greatSemi v s).2) t) ^ 2 = Real.pi ^ 2 := fun t => by
      have hd1 : ∀ i : Fin n, deriv (fun s => (greatSemi v s).1 i) t =
          Real.cos (Real.pi * t) * Real.pi * v i := fun i => by
        unfold greatSemi
        have h := (((hasDerivAt_id' t).const_mul Real.pi).sin).mul_const (v i)
        simpa using h.deriv
      have hd2 : deriv (fun s => (greatSemi v s).2) t = -Real.sin (Real.pi * t) * Real.pi := by
        unfold greatSemi
        have h := ((hasDerivAt_id' t).const_mul Real.pi).cos
        simpa using h.deriv
      unfold sqNorm
      simp_rw [hd1, hd2]
      have hfac : ∑ i : Fin n, (Real.cos (Real.pi * t) * Real.pi * v i) ^ 2 =
          (Real.cos (Real.pi * t) * Real.pi) ^ 2 * ∑ i : Fin n, (v i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, show ∑ i : Fin n, (v i) ^ 2 = 1 from hv]
      linear_combination Real.pi ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
    refine ⟨?_, ?_, ?_, hspeed, ?_, ?_⟩
    · intro t
      unfold greatSemi sqNorm
      have hfac : ∑ i : Fin n, (Real.sin (Real.pi * t) * v i) ^ 2 =
          (Real.sin (Real.pi * t)) ^ 2 * ∑ i : Fin n, (v i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, show ∑ i : Fin n, (v i) ^ 2 = 1 from hv, mul_one]
      exact Real.sin_sq_add_cos_sq _
    · unfold greatSemi; ext i <;> simp
    · unfold greatSemi; ext i <;> simp
    · simp_rw [hspeed]; simp
    · intro h
      have hhalf := congr_arg (fun f => (f (1 / 2)).1) h
      ext i
      have hi := congr_fun hhalf i
      unfold greatSemi at hi
      dsimp only at hi
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_mul, one_mul] at hi
      exact hi
  · -- (2) Orthogonal speed splitting and energy lower bound π²/2
    intro n α v hα hv hdα hdv hunit hα0 hα1
    have horth : ∀ t : ℝ, ∑ i : Fin n, v t i * deriv (fun s => v s i) t = 0 := fun t => by
      have hd : HasDerivAt (fun s => ∑ i : Fin n, (v s i) ^ 2)
          (∑ i : Fin n, 2 * v t i * deriv (fun s => v s i) t) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h := ((hv i) t).hasDerivAt.fun_pow 2
        have hv' : (2 : ℕ) * (v t i) ^ (2 - 1) * deriv (fun s => v s i) t =
            2 * v t i * deriv (fun s => v s i) t := by norm_num
        rwa [hv'] at h
      have hconst : (fun s => ∑ i : Fin n, (v s i) ^ 2) = fun _ => 1 := funext hunit
      rw [hconst] at hd
      have h0 := hd.unique (hasDerivAt_const t (1 : ℝ))
      have h2 : 2 * ∑ i : Fin n, v t i * deriv (fun s => v s i) t = 0 := by
        rw [Finset.mul_sum]; convert h0 using 1; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hsplit : ∀ t : ℝ,
        sqNorm (fun i => deriv (fun s => Real.sin (α s) * v s i) t) +
          (deriv (fun s => Real.cos (α s)) t) ^ 2 =
        (deriv α t) ^ 2 + (Real.sin (α t)) ^ 2 * sqNorm (fun i => deriv (fun s => v s i) t) :=
      fun t => by
        have hdi : ∀ i : Fin n, deriv (fun s => Real.sin (α s) * v s i) t =
            Real.cos (α t) * deriv α t * v t i + Real.sin (α t) * deriv (fun s => v s i) t :=
          fun i => ((hα t).hasDerivAt.sin.fun_mul ((hv i) t).hasDerivAt).deriv
        have hdz : deriv (fun s => Real.cos (α s)) t = -Real.sin (α t) * deriv α t :=
          (hα t).hasDerivAt.cos.deriv
        unfold sqNorm
        simp_rw [hdi, hdz]
        have hexp : ∑ i : Fin n, (Real.cos (α t) * deriv α t * v t i + Real.sin (α t) * deriv (fun s => v s i) t) ^ 2 =
            (Real.cos (α t) * deriv α t) ^ 2 * ∑ i : Fin n, (v t i) ^ 2 +
            2 * Real.cos (α t) * deriv α t * Real.sin (α t) * ∑ i : Fin n, v t i * deriv (fun s => v s i) t +
            (Real.sin (α t)) ^ 2 * ∑ i : Fin n, (deriv (fun s => v s i) t) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, show ∑ i : Fin n, (v t i) ^ 2 = 1 from hunit t, horth t]
        linear_combination (deriv α t) ^ 2 * Real.sin_sq_add_cos_sq (α t)
    refine ⟨hsplit, ?_⟩
    have hcont_a : Continuous (fun t => (deriv α t - Real.pi) ^ 2) := (hdα.sub continuous_const).pow 2
    have hcont_a2 : Continuous (fun t => (deriv α t) ^ 2) := hdα.pow 2
    have hcont_da : Continuous (deriv α) := hdα
    have hcont_s : Continuous (fun t => (Real.sin (α t)) ^ 2 * sqNorm (fun i => deriv (fun s => v s i) t)) :=
      ((Real.continuous_sin.comp hα.continuous).pow 2).mul
        (continuous_finset_sum Finset.univ fun i _ => (hdv i).pow 2)
    have hftc : (∫ t in (0 : ℝ)..1, deriv α t) = Real.pi := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hα t).hasDerivAt)
        (hdα.intervalIntegrable 0 1), hα1, hα0, sub_zero]
    have hcs : Real.pi ^ 2 ≤ ∫ t in (0 : ℝ)..1, (deriv α t) ^ 2 := by
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv α t - Real.pi) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
      have hi1 := hcont_a2.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      have hi2 := (hcont_da.const_mul (2 * Real.pi)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
      have hi3 := (continuous_const (y := Real.pi ^ 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
      have hcongr : (∫ t in (0 : ℝ)..1, (deriv α t - Real.pi) ^ 2) =
          (∫ t in (0 : ℝ)..1, (deriv α t) ^ 2) - 2 * Real.pi * (∫ t in (0 : ℝ)..1, deriv α t) + Real.pi ^ 2 := by
        have hfn : (fun t => (deriv α t - Real.pi) ^ 2) =
            fun t => (deriv α t) ^ 2 - 2 * Real.pi * deriv α t + Real.pi ^ 2 := funext fun t => by ring
        rw [hfn, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul]
        simp
      rw [hcongr, hftc] at hnn; linarith
    have hle : (∫ t in (0 : ℝ)..1, (deriv α t) ^ 2 / 2) ≤
        ∫ t in (0 : ℝ)..1, ((deriv α t) ^ 2 + (Real.sin (α t)) ^ 2 * sqNorm (fun i => deriv (fun s => v s i) t)) / 2 :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hcont_a2.div_const 2).intervalIntegrable 0 1)
        (((hcont_a2.add hcont_s).div_const 2).intervalIntegrable 0 1)
        fun t _ => by
          have hs_nn : 0 ≤ (Real.sin (α t)) ^ 2 * sqNorm (fun i => deriv (fun s => v s i) t) :=
            mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
          linarith
    have hhalf : (∫ t in (0 : ℝ)..1, (deriv α t) ^ 2 / 2) = (∫ t in (0 : ℝ)..1, (deriv α t) ^ 2) / 2 := by
      rw [intervalIntegral.integral_div]
    linarith
  · -- (3) Exact second variation Fourier integral
    intro k m hk hm
    have hval : (∫ t in (0 : ℝ)..1,
        (((m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 -
          ((k : ℝ) * Real.pi) ^ 2 * (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2)) =
        Real.pi ^ 2 / 2 * ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
      have hi1 : IntervalIntegrable (fun t => ((m : ℝ) * Real.pi) ^ 2 * (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2)
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t => ((k : ℝ) * Real.pi) ^ 2 * (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2)
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
      have hfn : (fun t => ((m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 -
          ((k : ℝ) * Real.pi) ^ 2 * (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2) =
          fun t => ((m : ℝ) * Real.pi) ^ 2 * (Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 -
            ((k : ℝ) * Real.pi) ^ 2 * (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2 :=
        funext fun t => by ring
      rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_sq_m_pi m hm, integral_sin_sq_m_pi m hm]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    have hpi : 0 < Real.pi ^ 2 / 2 := by positivity
    constructor
    · intro hlt
      have hsq : (m : ℝ) ^ 2 < (k : ℝ) ^ 2 := by nlinarith
      by_contra hge; push_neg at hge
      have hle : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      nlinarith
    · intro hlt
      have hlt' : (m : ℝ) < (k : ℝ) := by exact_mod_cast hlt
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq : (m : ℝ) ^ 2 < (k : ℝ) ^ 2 := by nlinarith
      exact mul_neg_of_pos_of_neg hpi (by linarith)
  · -- (4) Bott-Milnor Morse index (k - 1)(n - 1) ≥ n - 1
    intro n k hn hk
    refine ⟨by simp [Nat.card_Ico], ?_⟩
    have h1 : 1 ≤ k - 1 := by omega
    calc n - 1 = 1 * (n - 1) := by ring
      _ ≤ (k - 1) * (n - 1) := Nat.mul_le_mul_right _ h1
