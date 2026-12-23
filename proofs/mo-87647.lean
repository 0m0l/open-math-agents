import OMAStatements.S_mo_87647
import Mathlib

-- Credit: @pankajarm
-- Proof of Polya's theorem via Cauchy-integral divided differences (classical argument).


open Complex Metric Finset fwdDiff

namespace X387A

noncomputable def Qp (m N : ℕ) (z : ℂ) : ℂ := ∏ j ∈ range (N + 1), (z - ((m + j : ℕ) : ℂ))

lemma Qp_ne {R : ℝ} {m N : ℕ} (h : ((m + N : ℕ) : ℝ) < R) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) :
    Qp m N z ≠ 0 := by
  unfold Qp
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hj' : j ≤ N := by simp at hj; omega
  intro h0
  have : z = ((m + j : ℕ) : ℂ) := by linear_combination h0
  rw [mem_sphere_zero_iff_norm, this, Complex.norm_natCast] at hz
  have : ((m + j : ℕ) : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega)
  linarith

lemma Qp_cont (m N : ℕ) : Continuous (Qp m N) := by
  unfold Qp
  fun_prop

lemma Qp_succ_left (m N : ℕ) (z : ℂ) : Qp m (N + 1) z = Qp (m + 1) N z * (z - (m : ℂ)) := by
  unfold Qp
  rw [Finset.prod_range_succ']
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  omega

lemma Qp_succ_right (m N : ℕ) (z : ℂ) :
    Qp m (N + 1) z = Qp m N z * (z - ((m + (N + 1) : ℕ) : ℂ)) := by
  unfold Qp
  rw [Finset.prod_range_succ]

lemma key_int (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R : ℝ) :
    ∀ N m : ℕ, ((m + N : ℕ) : ℝ) < R →
      (N.factorial : ℂ) * (∮ z in C(0, R), (Qp m N z)⁻¹ * f z) = 2 * Real.pi * I * ((fwdDiff (1 : ℂ))^[N] f) m := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have hw : (m : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_natCast]; simpa using hm
    have := (hf.diffContOnCl (s := ball (0:ℂ) R)).circleIntegral_sub_inv_smul hw
    simp only [smul_eq_mul] at this
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Function.iterate_zero, id]
    rw [← this]
    congr 1
    funext z
    simp [Qp]
  | succ N ih =>
    intro m hm
    have hR : 0 ≤ R := le_trans (Nat.cast_nonneg _) hm.le
    have h1 : ((m + 1 + N : ℕ) : ℝ) < R := by
      have : m + 1 + N = m + (N + 1) := by omega
      rw [this]; exact hm
    have h0 : ((m + N : ℕ) : ℝ) < R := by
      have : ((m + N : ℕ) : ℝ) ≤ ((m + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hI1 := ih (m + 1) h1
    have hI0 := ih m h0
    have hcongr : (∮ z in C(0, R), (Qp m (N + 1) z)⁻¹ * f z) =
        ∮ z in C(0, R), ((N + 1 : ℂ)⁻¹ * ((Qp (m + 1) N z)⁻¹ * f z - (Qp m N z)⁻¹ * f z)) := by
      apply circleIntegral.integral_congr hR
      intro z hz
      have hb := Qp_ne hm hz
      have ha : Qp (m + 1) N z ≠ 0 := Qp_ne h1 hz
      have hc : Qp m N z ≠ 0 := Qp_ne h0 hz
      have e1 := Qp_succ_left m N z
      have e2 := Qp_succ_right m N z
      have hN : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have hzm : z - (m : ℂ) ≠ 0 := by
        intro h; rw [e1, h, mul_zero] at hb; exact hb rfl
      have hzn : z - ((m + (N + 1) : ℕ) : ℂ) ≠ 0 := by
        intro h; rw [e2, h, mul_zero] at hb; exact hb rfl
      have i1 : (Qp (m + 1) N z)⁻¹ = (z - m) * (Qp m (N + 1) z)⁻¹ := by
        rw [e1]; field_simp
      have i0 : (Qp m N z)⁻¹ = (z - ((m + (N + 1) : ℕ) : ℂ)) * (Qp m (N + 1) z)⁻¹ := by
        rw [e2]; field_simp
      dsimp only
      rw [i1, i0]
      push_cast
      field_simp
      ring
    have hint : ∀ m' : ℕ, ((m' + N : ℕ) : ℝ) < R →
        CircleIntegrable (fun z => (Qp m' N z)⁻¹ * f z) 0 R := by
      intro m' hm'
      apply ContinuousOn.circleIntegrable hR
      apply ContinuousOn.mul _ hf.continuous.continuousOn
      exact (Qp_cont m' N).continuousOn.inv₀ (fun z hz => Qp_ne hm' hz)
    rw [hcongr, circleIntegral.integral_const_mul, circleIntegral.integral_sub (hint _ h1) (hint _ h0)]
    rw [Function.iterate_succ_apply']
    simp only [fwdDiff]
    have e : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e]
    have hN : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    rw [Nat.factorial_succ]
    push_cast
    have : ((N : ℂ) + 1) * (N.factorial : ℂ) * (((N : ℂ) + 1)⁻¹ * ((∮ z in C(0, R), (Qp (m + 1) N z)⁻¹ * f z) -
        ∮ z in C(0, R), (Qp m N z)⁻¹ * f z)) =
        (N.factorial : ℂ) * (∮ z in C(0, R), (Qp (m + 1) N z)⁻¹ * f z) -
        (N.factorial : ℂ) * (∮ z in C(0, R), (Qp m N z)⁻¹ * f z) := by
      field_simp
    rw [this, hI0]
    push_cast at hI1
    rw [hI1]
    ring


lemma prodR (N : ℕ) : ∏ j ∈ range (N + 1), ((2 * (((N + 1 : ℕ)) : ℝ)) - (((0 + j : ℕ)) : ℝ)) =
    ((N + 1).factorial : ℝ) * ((N + 1).centralBinom : ℝ) := by
  have h1 := Nat.descFactorial_eq_prod_range (2 * (N + 1)) (N + 1)
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 : ((((N + 1).factorial * (N + 1).centralBinom : ℕ)) : ℝ) =
      ((∏ i ∈ range (N + 1), (2 * (N + 1) - i) : ℕ) : ℝ) := by rw [h1]
  push_cast at h2
  rw [h2]
  apply Finset.prod_congr rfl
  intro j hj
  have : j ≤ 2 * (N + 1) := by simp at hj; omega
  rw [Nat.cast_sub this]
  push_cast
  ring

lemma inv_bound (N : ℕ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (2 * (((N + 1 : ℕ)) : ℝ))) :
    ‖(Qp 0 N z)⁻¹‖ ≤ 2 * (((N + 1 : ℕ)) : ℝ) / (((N + 1).factorial : ℝ) * 4 ^ (N + 1)) := by
  have hzR : ‖z‖ = 2 * (((N + 1 : ℕ)) : ℝ) := by simpa using hz
  have hlow : ((N + 1).factorial : ℝ) * ((N + 1).centralBinom : ℝ) ≤ ‖Qp 0 N z‖ := by
    rw [← prodR, Qp, norm_prod]
    apply Finset.prod_le_prod
    · intro j hj
      have : j ≤ N := by simp at hj; omega
      have : (((0 + j : ℕ)) : ℝ) ≤ N := by simp; exact_mod_cast this
      push_cast at this ⊢
      linarith
    · intro j _
      have := norm_sub_norm_le z (((0 + j : ℕ)) : ℂ)
      rw [hzR, Complex.norm_natCast] at this
      exact this
  have hcb : (4 : ℝ) ^ (N + 1) ≤ 2 * (((N + 1 : ℕ)) : ℝ) * ((N + 1).centralBinom : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom (N + 1) (Nat.succ_pos N)
  have hf : (0 : ℝ) < ((N + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : (0 : ℝ) < ((N + 1).centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos _
  rw [norm_inv]
  calc ‖Qp 0 N z‖⁻¹ ≤ (((N + 1).factorial : ℝ) * ((N + 1).centralBinom : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hlow
    _ ≤ _ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

lemma diff_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c k : ℝ) (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) (N : ℕ) :
    ‖((fwdDiff (1 : ℂ))^[N] f) 0‖ ≤ 4 * (((N + 1 : ℕ)) : ℝ) * c * (Real.exp (2 * k) / 4) ^ (N + 1) := by
  set M : ℕ := N + 1 with hM
  have hMpos : (0 : ℝ) < M := by positivity
  set R : ℝ := 2 * (M : ℝ) with hR
  have hRpos : 0 < R := by positivity
  have hkey := key_int f hf R N 0 (by rw [hR, hM]; push_cast; linarith)
  have hint : ‖∮ z in C(0, R), (Qp 0 N z)⁻¹ * f z‖ ≤
      2 * Real.pi * R * ((2 * M / (M.factorial * 4 ^ M)) * (c * Real.exp (k * R))) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hRpos.le
    intro z hz
    rw [norm_mul]
    have hzR : ‖z‖ = R := by simpa using hz
    apply mul_le_mul (inv_bound N hz) _ (norm_nonneg _) (by positivity)
    rw [← hzR]; exact hb z
  have h2 : ‖(2 * Real.pi * I : ℂ) * ((fwdDiff (1 : ℂ))^[N] f) 0‖ =
      2 * Real.pi * ‖((fwdDiff (1 : ℂ))^[N] f) 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  have hk0 : ((0 : ℕ) : ℂ) = 0 := by simp
  rw [hk0] at hkey
  rw [← hkey, norm_mul, Complex.norm_natCast] at h2
  have hfac : (0 : ℝ) ≤ (N.factorial : ℝ) := by positivity
  have h3 : 2 * Real.pi * ‖((fwdDiff (1 : ℂ))^[N] f) 0‖ ≤
      (N.factorial : ℝ) * (2 * Real.pi * R * ((2 * M / (M.factorial * 4 ^ M)) * (c * Real.exp (k * R)))) := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left hint hfac
  have hexp : Real.exp (k * R) = Real.exp (2 * k) ^ M := by
    rw [← Real.exp_nat_mul, hR]; ring_nf
  have E : (N.factorial : ℝ) * (2 * Real.pi * R * ((2 * M / (M.factorial * 4 ^ M)) * (c * Real.exp (k * R)))) =
      2 * Real.pi * (4 * (M : ℝ) * c * (Real.exp (2 * k) / 4) ^ M) := by
    rw [div_pow, hexp, hM, Nat.factorial_succ, hR]
    push_cast
    field_simp
    rw [hM]; push_cast; ring
  rw [E] at h3
  have hpi : 0 < 2 * Real.pi := by positivity
  exact le_of_mul_le_mul_left h3 hpi

lemma lim_aux (p : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Filter.Tendsto (fun N : ℕ => ((((N + 1 : ℕ)) : ℝ)) ^ p * r ^ (N + 1)) Filter.atTop (nhds 0) := by
  have := tendsto_pow_const_mul_const_pow_of_abs_lt_one p (r := r) (by rw [abs_of_nonneg h0]; exact h1)
  exact (Filter.tendsto_add_atTop_iff_nat 1).mpr this

lemma int_diff (f : ℂ → ℂ) (hi : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) (N : ℕ) :
    ∃ a : ℤ, ((fwdDiff (1 : ℂ))^[N] f) 0 = (a : ℂ) := by
  choose m hm using hi
  refine ⟨∑ j ∈ range (N + 1), (-1 : ℤ) ^ (N - j) * (N.choose j : ℤ) * m j, ?_⟩
  rw [fwdDiff_iter_eq_sum_shift]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add, hm j]
  push_cast
  ring

lemma eventually_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c k : ℝ) (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) (hk : k < Real.log 2)
    (hi : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ((fwdDiff (1 : ℂ))^[N] f) 0 = 0 := by
  have hq0 : 0 ≤ Real.exp (2 * k) / 4 := by positivity
  have hq1 : Real.exp (2 * k) / 4 < 1 := by
    rw [div_lt_one (by norm_num)]
    have : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
      rw [show 2 * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    rw [this, Real.exp_lt_exp]; linarith
  have ht := (lim_aux 1 hq0 hq1).const_mul (4 * c)
  rw [mul_zero] at ht
  have hev := (tendsto_order.1 ht).2 1 one_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨a, ha⟩ := int_diff f hi N
  have hbd := diff_bound f hf c k hc hb N
  have hlt : ‖((fwdDiff (1 : ℂ))^[N] f) 0‖ < 1 := by
    refine lt_of_le_of_lt hbd ?_
    have := hN0 N hN
    simp only [pow_one] at this
    linarith
  rw [ha] at hlt ⊢
  rw [Complex.norm_intCast] at hlt
  have : |a| < 1 := by exact_mod_cast hlt
  rw [Int.abs_lt_one_iff] at this
  simp [this]


lemma newton_poly (f : ℂ → ℂ) (N0 : ℕ) (hz : ∀ N ≥ N0, ((fwdDiff (1 : ℂ))^[N] f) 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℕ, P.eval (n : ℂ) = f n := by
  refine ⟨∑ N ∈ range N0, Polynomial.C (((fwdDiff (1 : ℂ))^[N] f) 0 / (N.factorial : ℂ)) *
    descPochhammer ℂ N, fun n => ?_⟩
  have hs := shift_eq_sum_fwdDiff_iter (1 : ℂ) f n 0
  rw [nsmul_eq_mul, mul_one, zero_add] at hs
  rw [hs, Polynomial.eval_finsetSum]
  have e1 : ∀ N ∈ range N0, (Polynomial.C (((fwdDiff (1 : ℂ))^[N] f) 0 / (N.factorial : ℂ)) *
      descPochhammer ℂ N).eval (n : ℂ) = (n.choose N : ℂ) * ((fwdDiff (1 : ℂ))^[N] f) 0 := by
    intro N _
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    push_cast
    field_simp
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ j ∈ range (n + 1), n.choose j • ((fwdDiff (1 : ℂ))^[j] f) 0 =
      (n.choose j : ℂ) * ((fwdDiff (1 : ℂ))^[j] f) 0 := by
    intro j _; rw [nsmul_eq_mul]
  rw [Finset.sum_congr rfl e2]
  have s1 : ∑ N ∈ range N0, (n.choose N : ℂ) * ((fwdDiff (1 : ℂ))^[N] f) 0 =
      ∑ N ∈ range (n + 1 + N0), (n.choose N : ℂ) * ((fwdDiff (1 : ℂ))^[N] f) 0 := by
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x _ hx
      simp at hx
      rw [hz x hx, mul_zero]
  have s2 : ∑ N ∈ range (n + 1), (n.choose N : ℂ) * ((fwdDiff (1 : ℂ))^[N] f) 0 =
      ∑ N ∈ range (n + 1 + N0), (n.choose N : ℂ) * ((fwdDiff (1 : ℂ))^[N] f) 0 := by
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x _ hx
      simp at hx
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [s1, s2]

lemma factor (g : ℂ → ℂ) (hg : Differentiable ℂ g) : ∀ N : ℕ, (∀ j ≤ N, g (j : ℂ) = 0) →
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, g z = Qp 0 N z * h z := by
  have dsl : ∀ (u : ℂ → ℂ) (a : ℂ), Differentiable ℂ u → u a = 0 →
      Differentiable ℂ (dslope u a) ∧ ∀ z, u z = (z - a) * dslope u a z := by
    intro u a hu ha
    refine ⟨?_, fun z => ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).mpr hu.differentiableOn
    · have := sub_smul_dslope u a z
      rw [ha, sub_zero, smul_eq_mul] at this
      exact this.symm
  intro N
  induction N with
  | zero =>
    intro hz
    obtain ⟨h1, h2⟩ := dsl g 0 hg (by simpa using hz 0 le_rfl)
    refine ⟨_, h1, fun z => ?_⟩
    rw [h2 z]; simp [Qp]
  | succ N ih =>
    intro hz
    obtain ⟨h, hh, hgh⟩ := ih (fun j hj => hz j (by omega))
    have hQ : Qp 0 N ((N + 1 : ℕ) : ℂ) ≠ 0 := by
      apply Qp_ne (R := (N + 1 : ℕ)) (by push_cast; simp)
      rw [mem_sphere_zero_iff_norm, Complex.norm_natCast]
    have hN1 : h ((N + 1 : ℕ) : ℂ) = 0 := by
      have := hz (N + 1) le_rfl
      rw [hgh] at this
      exact (mul_eq_zero.mp this).resolve_left hQ
    obtain ⟨h1, h2⟩ := dsl h _ hh hN1
    refine ⟨_, h1, fun z => ?_⟩
    rw [hgh z, h2 z, Qp_succ_right]
    simp only [zero_add]
    ring

lemma poly_bound (P : Polynomial ℂ) : ∃ B : ℝ, 0 ≤ B ∧ ∃ d : ℕ, ∀ z : ℂ,
    ‖P.eval z‖ ≤ B * (1 + ‖z‖) ^ d := by
  refine ⟨∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖, by positivity, P.natDegree, fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi' : i ≤ P.natDegree := by simp at hi; omega
  calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖z‖) ^ P.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi'

lemma upper_Q (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Qp 0 N z‖ ≤ ((N + 1).factorial : ℝ) := by
  rw [Qp, norm_prod, ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  apply Finset.prod_le_prod
  · intro j _; exact norm_nonneg _
  · intro j _
    have := norm_sub_le z (j : ℂ)
    rw [Complex.norm_natCast] at this
    simp only [zero_add]
    linarith


lemma q_lt {k : ℝ} (hk : k < Real.log 2) : Real.exp (2 * k) / 4 < 1 := by
  rw [div_lt_one (by norm_num)]
  have : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
    rw [show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
  rw [this, Real.exp_lt_exp]; linarith

lemma vanish_near (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hzero : ∀ n : ℕ, g (n : ℂ) = 0)
    (c k B : ℝ) (d : ℕ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hk : k < Real.log 2)
    (hb : ∀ z : ℂ, ‖g z‖ ≤ c * Real.exp (k * ‖z‖) + B * (1 + ‖z‖) ^ d)
    (z0 : ℂ) (hz0 : ‖z0‖ ≤ 1) : g z0 = 0 := by
  have hq0 : 0 ≤ Real.exp (2 * k) / 4 := by positivity
  have hq1 := q_lt hk
  have hbound : ∀ N : ℕ, ‖g z0‖ ≤ 2 * c * ((((N + 1 : ℕ)) : ℝ) ^ 1 * (Real.exp (2 * k) / 4) ^ (N + 1)) +
      2 * B * 3 ^ d * ((((N + 1 : ℕ)) : ℝ) ^ (d + 1) * (1 / 4 : ℝ) ^ (N + 1)) := by
    intro N
    obtain ⟨h, hh, hgh⟩ := factor g hg N (fun j _ => hzero j)
    have hM1 : (1 : ℝ) ≤ (((N + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hRpos : (0 : ℝ) < 2 * (((N + 1 : ℕ)) : ℝ) := by positivity
    have hNR : (((0 + N : ℕ)) : ℝ) < 2 * (((N + 1 : ℕ)) : ℝ) := by push_cast; linarith
    have hh_b : ‖h z0‖ ≤ 2 * (((N + 1 : ℕ)) : ℝ) / (((N + 1).factorial : ℝ) * 4 ^ (N + 1)) *
        (c * Real.exp (k * (2 * (((N + 1 : ℕ)) : ℝ))) + B * (1 + 2 * (((N + 1 : ℕ)) : ℝ)) ^ d) := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (2 * (((N + 1 : ℕ)) : ℝ)))
        isBounded_ball hh.diffContOnCl
      · intro z hz
        rw [frontier_ball 0 hRpos.ne'] at hz
        have hQ := Qp_ne hNR hz
        have hzR : ‖z‖ = 2 * (((N + 1 : ℕ)) : ℝ) := by simpa using hz
        have e : h z = (Qp 0 N z)⁻¹ * g z := by rw [hgh z]; field_simp
        rw [e, norm_mul]
        apply mul_le_mul (inv_bound N hz) _ (norm_nonneg _) (by positivity)
        rw [← hzR]; exact hb z
      · rw [closure_ball 0 hRpos.ne', mem_closedBall_zero_iff]; linarith
    have hQ := upper_Q N hz0
    have hfac : (0 : ℝ) < ((N + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have step1 : ‖g z0‖ ≤ ((N + 1).factorial : ℝ) * (2 * (((N + 1 : ℕ)) : ℝ) /
        (((N + 1).factorial : ℝ) * 4 ^ (N + 1)) *
        (c * Real.exp (k * (2 * (((N + 1 : ℕ)) : ℝ))) + B * (1 + 2 * (((N + 1 : ℕ)) : ℝ)) ^ d)) := by
      rw [hgh z0, norm_mul]
      exact mul_le_mul hQ hh_b (norm_nonneg _) hfac.le
    have hexp : Real.exp (k * (2 * (((N + 1 : ℕ)) : ℝ))) = Real.exp (2 * k) ^ (N + 1) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp] at step1
    have hpow : (1 + 2 * (((N + 1 : ℕ)) : ℝ)) ^ d ≤ 3 ^ d * (((N + 1 : ℕ)) : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    calc ‖g z0‖ ≤ _ := step1
      _ = 2 * c * ((((N + 1 : ℕ)) : ℝ) ^ 1 * (Real.exp (2 * k) / 4) ^ (N + 1)) +
          2 * B * ((((N + 1 : ℕ)) : ℝ) * (1 + 2 * (((N + 1 : ℕ)) : ℝ)) ^ d * (1 / 4 : ℝ) ^ (N + 1)) := by
        rw [div_pow, one_div_pow]
        field_simp
      _ ≤ _ := by
        have : (((N + 1 : ℕ)) : ℝ) * (1 + 2 * (((N + 1 : ℕ)) : ℝ)) ^ d * (1 / 4 : ℝ) ^ (N + 1) ≤
            3 ^ d * ((((N + 1 : ℕ)) : ℝ) ^ (d + 1) * (1 / 4 : ℝ) ^ (N + 1)) := by
          calc (((N + 1 : ℕ)) : ℝ) * (1 + 2 * (((N + 1 : ℕ)) : ℝ)) ^ d * (1 / 4 : ℝ) ^ (N + 1) ≤
              (((N + 1 : ℕ)) : ℝ) * (3 ^ d * (((N + 1 : ℕ)) : ℝ) ^ d) * (1 / 4 : ℝ) ^ (N + 1) := by
                gcongr
            _ = _ := by ring
        have h2B : 0 ≤ 2 * B := by positivity
        have := mul_le_mul_of_nonneg_left this h2B
        linarith
  have ht := ((lim_aux 1 hq0 hq1).const_mul (2 * c)).add
    ((lim_aux (d + 1) (r := 1 / 4) (by norm_num) (by norm_num)).const_mul (2 * B * 3 ^ d))
  rw [mul_zero, mul_zero, add_zero] at ht
  have := ge_of_tendsto' ht hbound
  exact norm_le_zero_iff.mp this

theorem polya (f : ℂ → ℂ) (c k : ℝ) (hf : Differentiable ℂ f) (hc : 0 ≤ c)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) (hk : k < Real.log 2)
    (hi : ∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = f z := by
  obtain ⟨N0, hN0⟩ := eventually_zero f hf c k hc hb hk hi
  obtain ⟨P, hP⟩ := newton_poly f N0 hN0
  obtain ⟨B, hB, d, hPb⟩ := poly_bound P
  set g : ℂ → ℂ := fun z => f z - P.eval z with hgdef
  have hg : Differentiable ℂ g := hf.sub P.differentiable
  have hzero : ∀ n : ℕ, g (n : ℂ) = 0 := by intro n; simp [hgdef, hP n]
  have hgb : ∀ z : ℂ, ‖g z‖ ≤ c * Real.exp (k * ‖z‖) + B * (1 + ‖z‖) ^ d := by
    intro z
    exact (norm_sub_le _ _).trans (add_le_add (hb z) (hPb z))
  have hloc : ∀ z0 : ℂ, ‖z0‖ ≤ 1 → g z0 = 0 :=
    fun z0 hz0 => vanish_near g hg hzero c k B d hc hB hk hgb z0 hz0
  have han : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hev : g =ᶠ[nhds 0] 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact hloc z (le_of_lt (by simpa using hz))
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hev
  refine ⟨P, fun z => ?_⟩
  have := hall (Set.mem_univ z)
  simp only [hgdef, Pi.zero_apply] at this
  linear_combination -this

end X387A

theorem OMA.solution : type_of% @OMA.S_mo_87647.main :=
  fun f c k hf hc hb hk hi => X387A.polya f c k hf hc hb hk hi
