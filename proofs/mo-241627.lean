import OMAStatements.S_mo_241627

open OMA.S_mo_241627
open MeasureTheory Set intervalIntegral

namespace OMA.P_mo_241627

noncomputable def k (a : ℝ) : ℂ := -(a : ℂ) + (a : ℂ) * Complex.I
noncomputable def u (a : ℝ) (z : ℂ) : ℝ := (Complex.exp (k a * z)).re
noncomputable def w (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-a * p.1) * Real.exp (-a * p.2)

lemma bound (a : ℝ) (p : ℝ × ℝ) : |u a (planePoint p)| ≤ w a p := by
  unfold u
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [Complex.norm_exp, w, ← Real.exp_add]
  congr 1
  simp [k, planePoint, Complex.mul_re, Complex.mul_im]
  ring

lemma expEnd (a t : ℝ) (n : ℕ) (h : a * t = n * (2 * Real.pi)) :
    Complex.exp (k a * (t : ℂ)) = (Real.exp (-a * t) : ℂ) := by
  have he : k a * (t : ℂ) =
      ((-a * t : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    have hc : ((a : ℂ) * (t : ℂ)) = (n : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast h
    push_cast
    unfold k
    linear_combination Complex.I * hc
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]

lemma edgeInt (a l r : ℝ) (ha : 0 < a) (hl : ∃ n : ℕ, a * l = n * (2 * Real.pi))
    (hr : ∃ n : ℕ, a * r = n * (2 * Real.pi)) :
    (∫ t in l..r, u a (t : ℂ)) =
      (Real.exp (-a*l) - Real.exp (-a*r)) / (2*a) := by
  obtain ⟨m, hm⟩ := hl
  obtain ⟨n, hn⟩ := hr
  have hk : k a ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [k] at hh
    linarith
  change (∫ t in l..r, Complex.reCLM (Complex.exp (k a * (t : ℂ)))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (k a * (t : ℂ)))).intervalIntegrable l r), integral_exp_mul_complex hk,
    expEnd a l m hm, expEnd a r n hn]
  change ((↑(Real.exp (-a*r)) - ↑(Real.exp (-a*l))) / k a : ℂ).re = _
  rw [Complex.div_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, k,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero,
    zero_add, neg_zero, sub_self, zero_div]
  field_simp [ha.ne']
  <;> ring

lemma wInt (a : ℝ) (ha : 0 < a) :
    (∫ p in unitSquare, w a p) ≤ 1/a^2 := by
  have hi : (∫ x in Icc (0 : ℝ) 1, Real.exp (-a*x)) = (1 - Real.exp (-a))/a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := Real.exp) (-a)
    rw [integral_exp] at h
    simp at h
    apply (eq_div_iff ha.ne').2
    simp only [neg_mul]
    nlinarith
  unfold unitSquare w
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun x : ℝ => Real.exp (-a*x))
    (fun x : ℝ => Real.exp (-a*x)), hi]
  have h₁ : 0 ≤ (1 - Real.exp (-a))/a := by
    apply div_nonneg _ ha.le
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
    linarith
  have h₂ : (1 - Real.exp (-a))/a ≤ 1/a := by
    gcongr
    linarith [Real.exp_pos (-a)]
  calc
    _ ≤ (1/a)*(1/a) := mul_le_mul h₂ h₂ h₁ (by positivity)
    _ = _ := by ring

lemma sqBound (a : ℝ) (ha : 0 < a) : squareDifference (u a) ≤ 2/a^2 := by
  have hK : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hK2 := hK.prod hK
  have hvol : (∫ _ in unitSquare, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, Measure.volume_eq_prod, MeasureTheory.measureReal_def, unitSquare,
      Measure.prod_prod]
    simp [unitSquare, Real.volume_Icc]
  have hL : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => w a p.1)
      (unitSquare ×ˢ unitSquare) := by
    apply ContinuousOn.integrableOn_compact hK2
    unfold w
    fun_prop
  have hR : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => w a p.2)
      (unitSquare ×ˢ unitSquare) := by
    apply ContinuousOn.integrableOn_compact hK2
    unfold w
    fun_prop
  unfold squareDifference
  calc
    _ ≤ ∫ p in unitSquare ×ˢ unitSquare, w a p.1 + w a p.2 := by
      refine setIntegral_mono_on ?_ (hL.add hR) hK2.measurableSet ?_
      · apply ContinuousOn.integrableOn_compact hK2
        unfold u planePoint k
        fun_prop
      · intro p hp
        exact (abs_sub _ _).trans (add_le_add (bound a p.1) (bound a p.2))
    _ = 2 * (∫ p in unitSquare, w a p) := by
      rw [integral_add hL hR]
      have h₁ : (∫ p in unitSquare ×ˢ unitSquare, w a p.1) =
        ∫ p in unitSquare, w a p := by
        rw [Measure.volume_eq_prod]
        simpa [hvol] using (setIntegral_prod_mul (μ := volume) (ν := volume)
          (w a) (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare unitSquare)
      have h₂ : (∫ p in unitSquare ×ˢ unitSquare, w a p.2) =
        ∫ p in unitSquare, w a p := by
        rw [Measure.volume_eq_prod]
        simpa [hvol] using (setIntegral_prod_mul (μ := volume) (ν := volume)
          (fun _ : ℝ × ℝ => (1 : ℝ)) (w a) unitSquare unitSquare)
      rw [h₁, h₂]
      ring
    _ ≤ 2 * (1/a^2) := mul_le_mul_of_nonneg_left (wInt a ha) (by norm_num)
    _ = _ := by ring

end OMA.P_mo_241627

open OMA.P_mo_241627

theorem OMA.solution : type_of% @OMA.S_mo_241627.main := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * max C 0 + 2)
  let a : ℝ := 4 * Real.pi * n
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have ha' : (n : ℝ) ≤ a := by dsimp [a]; nlinarith [Real.pi_gt_three]
  have hmax := le_max_right C 0
  have ha : 0 < a := by linarith
  refine ⟨u a, ?_, ?_, by simp [u], ?_⟩
  · intro z hz
    apply AnalyticAt.harmonicAt_re
    fun_prop
  · intro p hp
    apply (bound a p).trans
    rw [w, ← Real.exp_add, Real.exp_le_one_iff]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hp.1.1)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hp.2.1)
  have e0 : ∃ m : ℕ, a * (0 : ℝ) = m * (2 * Real.pi) := ⟨0, by simp⟩
  have e1 : ∃ m : ℕ, a * (1/2 : ℝ) = m * (2 * Real.pi) := ⟨n, by dsimp [a]; ring⟩
  have e2 : ∃ m : ℕ, a * (1 : ℝ) = m * (2 * Real.pi) := ⟨2*n, by push_cast; dsimp [a]; ring⟩
  have he : Real.exp (-a/2) ≤ 1/2 := by
    rw [show -a/2 = -(a/2) by ring, Real.exp_neg]
    have h := Real.add_one_le_exp (a/2)
    rw [← one_div]
    apply (one_div_le (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/2)).2
    norm_num
    linarith
  have hbottom : 1/(8*a) ≤ bottomDifference (u a) := by
    unfold bottomDifference
    rw [edgeInt a 0 (1/2) ha e0 e1, edgeInt a (1/2) 1 ha e1 e2]
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [show -a*(1/2) = -a/2 by ring, show Real.exp (-a) = Real.exp (-a/2)*Real.exp (-a/2) by
      rw [← Real.exp_add]; congr 1; ring]
    have hsq : 1/4 ≤ (1 - Real.exp (-a/2))^2 := by nlinarith [sq_nonneg (Real.exp (-a/2) - 1/2)]
    calc
      _ = (1/4)/(2*a) := by ring
      _ ≤ (1 - Real.exp (-a/2))^2/(2*a) := div_le_div_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  have hs : 0 ≤ squareDifference (u a) := integral_nonneg fun p => abs_nonneg _
  calc
    C * squareDifference (u a) ≤ max C 0 * squareDifference (u a) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hs
    _ ≤ max C 0 * (2/a^2) := mul_le_mul_of_nonneg_left (sqBound a ha) hmax
    _ < 1/(8*a) := by
      rw [show max C 0 * (2/a^2) = (2 * max C 0)/a^2 by ring]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_pos ha (show 0 < a - 16 * max C 0 by linarith)]
    _ ≤ _ := hbottom.trans (le_abs_self _)
