import OMAStatements.S_mo_412827

open Polynomial Filter Topology

namespace OMA.P412827

lemma tendsto_poly_mul_exp (P : ℝ[X]) (m : ℕ) :
    Tendsto (fun t => P.eval t * Real.exp t ^ (m + 1)) atBot (𝓝 0) := by
  have key : ∀ j : ℕ, Tendsto (fun t : ℝ => t ^ j * Real.exp t ^ (m + 1)) atBot (𝓝 0) := by
    intro j
    have h1 : Tendsto (fun t : ℝ => (-t) ^ j * Real.exp (-(-t))) atBot (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp tendsto_neg_atBot_atTop
    apply squeeze_zero_norm' _ h1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonpos ht, neg_neg,
      abs_of_pos (pow_pos (Real.exp_pos t) _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    calc Real.exp t ^ (m + 1) = Real.exp t * Real.exp t ^ m := by ring
      _ ≤ Real.exp t * 1 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
          exact pow_le_one₀ (Real.exp_pos t).le (Real.exp_le_one_iff.mpr ht)
      _ = Real.exp t := mul_one _
  have hfun : (fun t => P.eval t * Real.exp t ^ (m + 1)) = fun t =>
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (t ^ j * Real.exp t ^ (m + 1)) := by
    funext t
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun]
  have := tendsto_finsetSum (Finset.range (P.natDegree + 1))
    (fun j _ => (key j).const_mul (P.coeff j))
  simpa using this

lemma eq_zero_of_tendsto (P : ℝ[X]) (h : Tendsto (fun t => P.eval t) atBot (𝓝 0)) : P = 0 := by
  set Q := P.comp (-X) with hQ
  have hQe : ∀ s, Q.eval s = P.eval (-s) := by intro s; simp [hQ]
  have h2 : Tendsto (fun s => Q.eval s) atTop (𝓝 0) := by
    simp only [hQe]; exact h.comp tendsto_neg_atTop_atBot
  have hdeg : ¬ 0 < Q.degree := by
    intro hd
    have h3 := Polynomial.abs_tendsto_atTop Q hd
    have h4 : Tendsto (fun s => |Q.eval s|) atTop (𝓝 0) := by simpa using h2.abs
    exact not_tendsto_atTop_of_tendsto_nhds h4 h3
  have hQC : Q = C (Q.coeff 0) := eq_C_of_degree_le_zero (not_lt.mp hdeg)
  have hc : Q.coeff 0 = 0 := by
    have h3 : Tendsto (fun s => Q.eval s) atTop (𝓝 (Q.coeff 0)) := by
      rw [hQC]; simp
    exact tendsto_nhds_unique h3 h2
  apply Polynomial.funext
  intro r
  have : P.eval r = Q.eval (-r) := by rw [hQe, neg_neg]
  rw [this, hQC, hc]
  simp

lemma eval_aeval_X (c : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun _ => (X : ℝ[X])) c).eval t = MvPolynomial.eval (fun _ => t) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma mv_eq_zero (c : MvPolynomial (Fin 1) ℝ) (h : ∀ t : ℝ, MvPolynomial.eval (fun _ => t) c = 0) :
    c = 0 := by
  apply MvPolynomial.funext
  intro x
  have hx : x = fun _ => x 0 := by
    funext i; fin_cases i; rfl
  rw [hx, h, map_zero]

lemma core (n : ℕ) : ∀ Q : Polynomial (MvPolynomial (Fin 1) ℝ), Q.natDegree < n →
    (∀ t, (Q.map (MvPolynomial.eval (fun _ => t))).eval (Real.exp t) = 0) → Q = 0 := by
  induction n with
  | zero => intro Q hQ; omega
  | succ n ih =>
    intro Q hQn hQ
    set c := Q.coeff 0 with hc
    set R := Q.divX with hR
    have hdecomp : Q = X * R + C c := (X_mul_divX_add Q).symm
    set G : ℝ → ℝ := fun t => (R.map (MvPolynomial.eval (fun _ => t))).eval (Real.exp t) with hG
    have hrel : ∀ t, Real.exp t * G t + MvPolynomial.eval (fun _ => t) c = 0 := by
      intro t
      have := hQ t
      rw [hdecomp] at this
      simpa [hG] using this
    -- G t * exp t tends to zero at -infinity
    have hGt : Tendsto (fun t => Real.exp t * G t) atBot (𝓝 0) := by
      have hfun : (fun t => Real.exp t * G t) = fun t =>
          ∑ k ∈ Finset.range (R.natDegree + 1),
            (MvPolynomial.aeval (fun _ => (X : ℝ[X])) (R.coeff k)).eval t * Real.exp t ^ (k + 1) := by
        funext t
        simp only [hG]
        rw [eval_eq_sum_range' (n := R.natDegree + 1)
          (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coeff_map, eval_aeval_X]
        ring
      rw [hfun]
      have := tendsto_finsetSum (Finset.range (R.natDegree + 1))
        (fun k _ => tendsto_poly_mul_exp (MvPolynomial.aeval (fun _ => (X : ℝ[X])) (R.coeff k)) k)
      simpa using this
    have hcz : c = 0 := by
      have hP := eq_zero_of_tendsto (MvPolynomial.aeval (fun _ => (X : ℝ[X])) c) (by
        have : (fun t => (MvPolynomial.aeval (fun _ => (X : ℝ[X])) c).eval t) =
            fun t => -(Real.exp t * G t) := by
          funext t; rw [eval_aeval_X]; linarith [hrel t]
        rw [this]; simpa using hGt.neg)
      apply mv_eq_zero
      intro t
      rw [← eval_aeval_X, hP, eval_zero]
    have hGz : ∀ t, G t = 0 := by
      intro t
      have h1 := hrel t
      rw [hcz, map_zero, add_zero] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (Real.exp_pos t).ne'
      · exact h
    have hRz : R = 0 := by
      by_cases hR0 : R = 0
      · exact hR0
      · have hQ0 : Q.natDegree ≠ 0 := by
          intro h0
          apply hR0
          rw [hR]
          exact divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero h0)
        have hRdeg : R.natDegree < n := by
          rw [hR, natDegree_divX_eq_natDegree_tsub_one]
          omega
        exact ih R hRdeg hGz
    rw [hdecomp, hRz, hcz]
    simp

lemma aeval_pi_apply (f : Fin 2 → ℝ → ℝ) (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    MvPolynomial.aeval f p t = MvPolynomial.eval (fun i => f i t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma indep_fun : AlgebraicIndependent ℝ ![(fun t : ℝ => t), Real.exp] := by
  have h : AlgebraicIndependent ℝ ![Real.exp, (fun t : ℝ => t)] := by
    rw [algebraicIndependent_iff]
    intro p hp
    have hQ := core _ (MvPolynomial.finSuccEquiv ℝ 1 p) (Nat.lt_succ_self _) (fun t => by
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      have := congrFun hp t
      have hpt : (fun i => ![Real.exp, fun t : ℝ => t] i t) =
          (Fin.cons (Real.exp t) (fun _ => t) : Fin 2 → ℝ) := by
        funext i; fin_cases i <;> rfl
      rw [aeval_pi_apply, Pi.zero_apply, hpt] at this
      exact this)
    exact (MvPolynomial.finSuccEquiv ℝ 1).injective (by rw [hQ, map_zero])
  exact (algebraicIndependent_equiv' (Equiv.swap 0 1)
    (by funext i; fin_cases i <;> rfl)).mpr h

end OMA.P412827

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_412827.main := by
  intro x e hx he
  apply AlgebraicIndependent.of_comp ContMDiffMap.coeFnAlgHom
  convert OMA.P412827.indep_fun using 1
  funext i
  fin_cases i
  · funext t
    exact hx t
  · funext t
    exact he t
