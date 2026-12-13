import OMAStatements.S_oeis_a088500

open OMA.S_oeis_a088500 MeasureTheory Set Real

noncomputable def F (n : ℕ) (t x : ℝ) : ℝ := pochhammer (2 * x) n * exp (-(2 * x + n) * log (1 - t)) * exp (-x)

noncomputable def B (n : ℕ) (x : ℝ) : ℝ := 7 ^ n * n.factorial * exp (2 * n / 7) * exp (-(3 / 7) * x)

lemma hl {t : ℝ} (ht : t ≤ 1 / 8) : -(1 / 7) ≤ log (1 - t) := by
  have := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - t)
  have : (1 - t)⁻¹ ≤ 8 / 7 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

lemma bd (n : ℕ) {t x : ℝ} (ht : t ≤ 1 / 8) (hx : 0 ≤ x) : ‖F n t x‖ ≤ B n x := by
  have hp : pochhammer (2 * x) n ≤ (2 * x + n) ^ n := by
    refine (Finset.prod_le_prod (g := fun _ => 2 * x + (n : ℝ)) (fun k _ => by positivity) fun k hk => ?_).trans_eq (by simp)
    simp at hk; linarith [show (k : ℝ) ≤ n by exact_mod_cast hk.le]
  have h := pow_div_factorial_le_exp ((2 * x + n) / 7) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * x + n) (by linarith [hl ht] : 0 ≤ log (1 - t) + 1 / 7)
  rw [norm_of_nonneg (by unfold F pochhammer; positivity)]
  calc _ ≤ 7 ^ n * n.factorial * exp ((2 * x + n) / 7) * exp ((2 * x + n) / 7) * exp (-x) := by
        unfold F; gcongr
        · exact hp.trans (by linarith)
        · linarith
    _ = _ := by simp only [B, mul_assoc, ← exp_add]; ring_nf

lemma Fc (n : ℕ) (t : ℝ) : Continuous (F n t) := by
  unfold F pochhammer
  fun_prop

lemma hd (n : ℕ) (x : ℝ) {t : ℝ} (ht : t < 1) : HasDerivAt (F n · x) (F (n + 1) t x) t := by
  have := ((((hasDerivAt_id' t).const_sub 1).log (by linarith)).const_mul (-(2 * x + n))).exp.const_mul
    (pochhammer (2 * x) n) |>.mul_const (exp (-x))
  refine this.congr_deriv ?_
  unfold F pochhammer
  rw [Finset.prod_range_succ, show -(2 * x + ↑(n + 1)) * log (1 - t) = -(2 * x + n) * log (1 - t) + -log (1 - t) by
    push_cast; ring, exp_add, exp_neg (log _), exp_log (by linarith)]
  field_simp

lemma Bi (n : ℕ) : Integrable (B n) (volume.restrict (Ioi 0)) := by
  unfold B; exact (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 3 / 7)).const_mul _

lemma Fi (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 8) : Integrable (F n t) (volume.restrict (Ioi 0)) :=
  (Bi n).mono' (Fc n t).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ hx => bd n ht (le_of_lt hx)))

lemma it (n : ℕ) : ∀ t ∈ Ioo (-(1 / 8) : ℝ) (1 / 8), iteratedDeriv n egf t = ∫ x in Ioi 0, F n t x := by
  induction n with
  | zero =>
    intro t ht
    have := hl ht.2.le
    rw [iteratedDeriv_zero, show F 0 t = fun x => exp (-(1 + 2 * log (1 - t)) * x) by
      ext; unfold F pochhammer; rw [Finset.prod_range_zero, one_mul, ← exp_add]; push_cast; ring_nf,
      integral_exp_mul_Ioi (by linarith) 0, egf]
    field_simp
    simp
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) ih),
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := B (n + 1)) (Ioo_mem_nhds ht.1 ht.2)
        (.of_forall fun s => (Fc n s).aestronglyMeasurable) (Fi n ht.2.le) (Fc (n + 1) t).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx s hs => bd (n + 1) hs.2.le (le_of_lt hx)))
        (Bi (n + 1)) (.of_forall fun x s hs => hd n x (by linarith [hs.2]))).2.deriv]

theorem OMA.solution : type_of% @OMA.S_oeis_a088500.main := by
  intro n
  rw [a, it n 0 (by norm_num)]
  simp [F, div_eq_mul_inv, exp_neg]
