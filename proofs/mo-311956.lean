import OMAStatements.S_mo_311956
import Mathlib

namespace OMA.P_mo_311956

open OMA.S_mo_311956 Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- the terms of the lacunary series -/
noncomputable def term (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (n : ℕ) : ℚ_[p] := (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial

lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

lemma pinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by have := one_lt_p (p := p); positivity

lemma pinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_p

lemma norm_p_pow' (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ)⁻¹ ^ n := by
  rw [norm_pow, Padic.norm_p, inv_pow]

lemma norm_term_le (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (N n : ℕ) (hn : N ≤ n) :
    ‖term p x n‖ ≤ (p : ℝ)⁻¹ ^ (N + 1) * ‖x‖ ^ (N + 1).factorial := by
  rw [term, norm_mul, norm_p_pow', norm_pow]
  have h0 := pinv_nonneg (p := p)
  have h1 := pinv_lt_one (p := p)
  apply mul_le_mul
  · exact pow_le_pow_of_le_one h0 h1.le (by omega)
  · exact pow_le_pow_of_le_one (norm_nonneg _) hx (Nat.factorial_le (by omega))
  · positivity
  · positivity

lemma summable_term (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : Summable (term p x) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply squeeze_zero_norm (fun n => (norm_term_le x hx n n le_rfl).trans
    (mul_le_of_le_one_right (by have := pinv_nonneg (p := p); positivity)
      (pow_le_one₀ (norm_nonneg _) hx)))
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (pinv_nonneg (p := p)) (pinv_lt_one (p := p))
  exact this.comp (Filter.tendsto_add_atTop_nat 1)

lemma lac_eq (x : ℚ_[p]) : lacunary p x = ∑' n, term p x n := rfl

lemma norm_tail_le (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (N : ℕ) :
    ‖∑' n, term p x (n + N)‖ ≤ (p : ℝ)⁻¹ ^ (N + 1) * ‖x‖ ^ (N + 1).factorial := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
  · have := pinv_nonneg (p := p); positivity
  · intro n; exact norm_term_le x hx N (n + N) (by omega)

lemma norm_lac_le (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ‖lacunary p x‖ ≤ 1 := by
  have := norm_tail_le x hx 0
  simp only [add_zero] at this
  refine this.trans ?_
  have h0 := pinv_nonneg (p := p)
  have h1 := pinv_lt_one (p := p)
  calc (p : ℝ)⁻¹ ^ (0 + 1) * ‖x‖ ^ (0 + 1).factorial ≤ 1 * 1 := by
        apply mul_le_mul _ (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (by norm_num)
        simpa using h1.le
    _ = 1 := by norm_num

/-- partial sums as polynomials -/
noncomputable def FN (p : ℕ) [Fact p.Prime] (N : ℕ) : ℚ_[p][X] :=
  ∑ n ∈ Finset.range N, C ((p : ℚ_[p]) ^ (n + 1)) * X ^ (n + 1).factorial

lemma FN_eval (x : ℚ_[p]) (N : ℕ) : (FN p N).eval x = ∑ n ∈ Finset.range N, term p x n := by
  simp [FN, term, eval_finsetSum]

lemma lac_split (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) (N : ℕ) :
    lacunary p x = (FN p N).eval x + ∑' n, term p x (n + N) := by
  rw [FN_eval, lac_eq, ← (summable_term x hx).sum_add_tsum_nat_add N]

lemma FN_natDegree (N : ℕ) : (FN p N).natDegree ≤ N.factorial := by
  unfold FN
  apply natDegree_sum_le_of_forall_le
  intro n hn
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.factorial_le (Finset.mem_range.1 hn)

/-- Lipschitz bound for polynomials on the unit polydisc -/
lemma lip (P : MvPolynomial (Fin 2) ℚ_[p]) : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ z z' : Fin 2 → ℚ_[p], (∀ i, ‖z i‖ ≤ 1) → (∀ i, ‖z' i‖ ≤ 1) →
      ‖MvPolynomial.eval z P‖ ≤ B ∧
      ‖MvPolynomial.eval z P - MvPolynomial.eval z' P‖ ≤ C * (‖z 0 - z' 0‖ + ‖z 1 - z' 1‖) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, le_rfl, fun z z' _ _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨B1, C1, hB1, hC1, h1⟩ := hP
    obtain ⟨B2, C2, hB2, hC2, h2⟩ := hQ
    refine ⟨B1 + B2, C1 + C2, by positivity, by positivity, fun z z' hz hz' => ?_⟩
    obtain ⟨a1, b1⟩ := h1 z z' hz hz'
    obtain ⟨a2, b2⟩ := h2 z z' hz hz'
    simp only [map_add]
    constructor
    · exact (norm_add_le _ _).trans (by linarith)
    · have : MvPolynomial.eval z P + MvPolynomial.eval z Q -
          (MvPolynomial.eval z' P + MvPolynomial.eval z' Q) =
          (MvPolynomial.eval z P - MvPolynomial.eval z' P) +
          (MvPolynomial.eval z Q - MvPolynomial.eval z' Q) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have hD : 0 ≤ ‖z 0 - z' 0‖ + ‖z 1 - z' 1‖ := by positivity
      nlinarith
  | mul_X P i hP =>
    obtain ⟨B1, C1, hB1, hC1, h1⟩ := hP
    refine ⟨B1, C1 + B1, hB1, by positivity, fun z z' hz hz' => ?_⟩
    obtain ⟨a1, b1⟩ := h1 z z' hz hz'
    obtain ⟨a1', -⟩ := h1 z' z hz' hz
    simp only [map_mul, MvPolynomial.eval_X]
    constructor
    · rw [norm_mul]
      calc ‖MvPolynomial.eval z P‖ * ‖z i‖ ≤ B1 * 1 :=
            mul_le_mul a1 (hz i) (norm_nonneg _) hB1
        _ = B1 := mul_one _
    · have : MvPolynomial.eval z P * z i - MvPolynomial.eval z' P * z' i =
          (MvPolynomial.eval z P - MvPolynomial.eval z' P) * z i +
          MvPolynomial.eval z' P * (z i - z' i) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hD : 0 ≤ ‖z 0 - z' 0‖ + ‖z 1 - z' 1‖ := by positivity
      have hi : ‖z i - z' i‖ ≤ ‖z 0 - z' 0‖ + ‖z 1 - z' 1‖ := by
        fin_cases i
        · simp
        · simp
      have e1 : ‖MvPolynomial.eval z P - MvPolynomial.eval z' P‖ * ‖z i‖ ≤
          C1 * (‖z 0 - z' 0‖ + ‖z 1 - z' 1‖) :=
        (mul_le_mul b1 (hz i) (norm_nonneg _) (by positivity)).trans (by rw [mul_one])
      have e2 : ‖MvPolynomial.eval z' P‖ * ‖z i - z' i‖ ≤
          B1 * (‖z 0 - z' 0‖ + ‖z 1 - z' 1‖) :=
        mul_le_mul a1' hi (norm_nonneg _) hB1
      nlinarith

/-- degree bound for substitution into univariate polynomials -/
lemma deg_aeval (P : MvPolynomial (Fin 2) ℚ_[p]) : ∃ d : ℕ, ∀ D : ℕ, ∀ g : Fin 2 → ℚ_[p][X],
    (∀ i, (g i).natDegree ≤ D) → (MvPolynomial.aeval g P).natDegree ≤ d * D := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun D g _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨d1, h1⟩ := hP
    obtain ⟨d2, h2⟩ := hQ
    refine ⟨d1 + d2, fun D g hg => ?_⟩
    rw [map_add]
    refine (natDegree_add_le _ _).trans ?_
    have := h1 D g hg
    have := h2 D g hg
    rw [add_mul]
    omega
  | mul_X P i hP =>
    obtain ⟨d1, h1⟩ := hP
    refine ⟨d1 + 1, fun D g hg => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    refine natDegree_mul_le.trans ?_
    have := h1 D g hg
    have := hg i
    rw [add_mul, one_mul]
    omega

lemma eval_aeval_eq (P : MvPolynomial (Fin 2) ℚ_[p]) (g : Fin 2 → ℚ_[p][X]) (t : ℚ_[p]) :
    (MvPolynomial.aeval g P).eval t = MvPolynomial.eval (fun i => (g i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- a polynomial of degree below M bounded by C * |p^m|^M vanishes -/
lemma poly_zero (G : ℚ_[p][X]) (M : ℕ) (hG : G.natDegree < M) (C : ℝ)
    (hb : ∀ m : ℕ, ‖G.eval ((p : ℚ_[p]) ^ m)‖ ≤ C * ((p : ℝ)⁻¹ ^ m) ^ M) : G = 0 := by
  by_contra hG
  set k := G.natTrailingDegree with hkdef
  have hk : k ≤ G.natDegree := natTrailingDegree_le_natDegree G
  obtain ⟨H, hH⟩ : X ^ k ∣ G := by
    rw [X_pow_dvd_iff]; intro d hd; exact coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : H.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    have : G.coeff k = H.coeff 0 := by
      rw [hH, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    rw [← this]
    exact mt trailingCoeff_eq_zero.1 hG
  set r : ℝ := (p : ℝ)⁻¹ with hrdef
  have hr0 : 0 < r := by have := one_lt_p (p := p); positivity
  have hr1 : r < 1 := pinv_lt_one
  have hpm : Filter.Tendsto (fun m : ℕ => (p : ℚ_[p]) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [Padic.norm_p]; exact hr1)
  have hlim : Filter.Tendsto (fun m : ℕ => ‖H.eval ((p : ℚ_[p]) ^ m)‖) Filter.atTop
      (nhds ‖H.eval 0‖) :=
    ((H.continuous.tendsto 0).comp hpm).norm
  have hbound : ∀ m : ℕ, ‖H.eval ((p : ℚ_[p]) ^ m)‖ ≤ |C| * r ^ m := by
    intro m
    have hb' := hb m
    rw [hH, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, norm_p_pow'] at hb'
    set q := r ^ m with hqdef
    have hq : 0 < q := pow_pos hr0 m
    have hq1 : q ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hM : q ^ M = q ^ k * q ^ (M - k) := by rw [← pow_add]; congr 1; omega
    rw [hM] at hb'
    have hqk : 0 < q ^ k := pow_pos hq k
    have e1 : ‖H.eval ((p : ℚ_[p]) ^ m)‖ ≤ C * q ^ (M - k) := by
      apply le_of_mul_le_mul_left _ hqk
      calc q ^ k * ‖H.eval ((p : ℚ_[p]) ^ m)‖ ≤ C * (q ^ k * q ^ (M - k)) := hb'
        _ = q ^ k * (C * q ^ (M - k)) := by ring
    have e2 : q ^ (M - k) ≤ q := pow_le_of_le_one hq.le hq1 (by omega)
    calc ‖H.eval ((p : ℚ_[p]) ^ m)‖ ≤ C * q ^ (M - k) := e1
      _ ≤ |C| * q ^ (M - k) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * q := mul_le_mul_of_nonneg_left e2 (abs_nonneg C)
  have hz : Filter.Tendsto (fun m : ℕ => ‖H.eval ((p : ℚ_[p]) ^ m)‖) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul |C|
    rw [mul_zero] at this
    exact squeeze_zero (fun m => norm_nonneg _) hbound this
  have := tendsto_nhds_unique hlim hz
  exact h0 (norm_eq_zero.1 this)

lemma FN_eval_pow (m N : ℕ) : (FN p N).eval ((p : ℚ_[p]) ^ m) =
    ((∑ n ∈ Finset.range N, p ^ (n + 1) * (p ^ m) ^ (n + 1).factorial : ℕ) : ℚ_[p]) := by
  simp [FN_eval, term]

lemma FN_strictMono (m : ℕ) : StrictMono (fun N =>
    (∑ n ∈ Finset.range N, p ^ (n + 1) * (p ^ m) ^ (n + 1).factorial : ℕ)) := by
  apply strictMono_nat_of_lt_succ
  intro N
  simp only [Finset.sum_range_succ]
  have : 0 < p ^ (N + 1) * (p ^ m) ^ (N + 1).factorial := by
    have := hp.out.pos; positivity
  omega

lemma norm_natCast_le (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (n : ℤ)
  simpa using this

lemma norm_p_pow_le (m : ℕ) : ‖(p : ℚ_[p]) ^ m‖ ≤ 1 := by
  rw [norm_p_pow']; exact pow_le_one₀ pinv_nonneg pinv_lt_one.le

/-- transcendence of the lacunary series, in the form needed -/
lemma trans (P : MvPolynomial (Fin 2) ℚ_[p])
    (h : ∀ x : ℚ_[p], ‖x‖ ≤ 1 → MvPolynomial.eval ![x, lacunary p x] P = 0) : P = 0 := by
  obtain ⟨B, C, hB, hC, hL⟩ := lip P
  obtain ⟨d, hd⟩ := deg_aeval P
  -- step 1: for N ≥ d + 1 the polynomial P(X, F_N(X)) vanishes
  have step1 : ∀ N, d + 1 ≤ N → MvPolynomial.aeval ![X, FN p N] P = 0 := by
    intro N hN
    apply poly_zero _ (N + 1).factorial
    · refine (hd N.factorial _ ?_).trans_lt ?_
      · intro i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, natDegree_X]
          exact Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
        · simpa using FN_natDegree N
      · rw [Nat.factorial_succ]
        have := Nat.factorial_pos N
        nlinarith
    · intro m
      rw [eval_aeval_eq]
      set t := (p : ℚ_[p]) ^ m
      have ht : ‖t‖ ≤ 1 := norm_p_pow_le m
      have hz : (fun i => (![X, FN p N] i).eval t) = ![t, (FN p N).eval t] := by
        funext i; fin_cases i <;> simp
      rw [hz]
      have h0 := h t ht
      have hF : ‖(FN p N).eval t‖ ≤ 1 := by rw [FN_eval_pow]; exact norm_natCast_le _
      have hl := norm_lac_le t ht
      have hb1 : ∀ i, ‖(![t, (FN p N).eval t] : Fin 2 → ℚ_[p]) i‖ ≤ 1 := by
        intro i; fin_cases i <;> simpa
      have hb2 : ∀ i, ‖(![t, lacunary p t] : Fin 2 → ℚ_[p]) i‖ ≤ 1 := by
        intro i; fin_cases i <;> simpa
      obtain ⟨-, hdiff⟩ := hL _ _ hb1 hb2
      rw [h0, sub_zero] at hdiff
      refine hdiff.trans ?_
      simp only [Fin.isValue, Matrix.cons_val_zero, sub_self, norm_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add]
      rw [lac_split t ht N, sub_add_cancel_left, norm_neg]
      have := norm_tail_le t ht N
      rw [norm_p_pow'] at this
      calc C * ‖∑' n, term p t (n + N)‖ ≤ C * ((p : ℝ)⁻¹ ^ (N + 1) * ((p : ℝ)⁻¹ ^ m) ^ (N + 1).factorial) :=
            mul_le_mul_of_nonneg_left this hC
        _ ≤ C * (1 * ((p : ℝ)⁻¹ ^ m) ^ (N + 1).factorial) := by
            apply mul_le_mul_of_nonneg_left _ hC
            apply mul_le_mul_of_nonneg_right (pow_le_one₀ pinv_nonneg pinv_lt_one.le)
            have := pinv_nonneg (p := p); positivity
        _ = C * ((p : ℝ)⁻¹ ^ m) ^ (N + 1).factorial := by rw [one_mul]
  -- step 2: for each m, P(p^m, y) vanishes for all y
  have step2 : ∀ m : ℕ, ∀ y : ℚ_[p], MvPolynomial.eval ![(p : ℚ_[p]) ^ m, y] P = 0 := by
    intro m
    set U : ℚ_[p][X] := MvPolynomial.aeval ![Polynomial.C ((p : ℚ_[p]) ^ m), X] P with hU
    have hroot : ∀ N, d + 1 ≤ N → U.IsRoot ((FN p N).eval ((p : ℚ_[p]) ^ m)) := by
      intro N hN
      have := congrArg (fun G : ℚ_[p][X] => G.eval ((p : ℚ_[p]) ^ m)) (step1 N hN)
      simp only [eval_aeval_eq, eval_zero] at this
      rw [IsRoot, hU, eval_aeval_eq]
      have e : (fun i => (![Polynomial.C ((p : ℚ_[p]) ^ m), X] i).eval ((FN p N).eval ((p : ℚ_[p]) ^ m)))
          = (fun i => (![X, FN p N] i).eval ((p : ℚ_[p]) ^ m)) := by
        funext i; fin_cases i <;> simp
      rw [e]; exact this
    have hU0 : U = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem
        (f := fun N : ℕ => (FN p (N + d + 1)).eval ((p : ℚ_[p]) ^ m))
      · intro a b hab
        simp only [FN_eval_pow, Nat.cast_inj] at hab
        have := (FN_strictMono (p := p) m).injective hab
        omega
      · intro N
        exact hroot _ (by omega)
    intro y
    have := congrArg (fun G : ℚ_[p][X] => G.eval y) hU0
    simp only [hU, eval_aeval_eq, eval_zero] at this
    have e : (fun i => (![Polynomial.C ((p : ℚ_[p]) ^ m), X] i).eval y) = ![(p : ℚ_[p]) ^ m, y] := by
      funext i; fin_cases i <;> simp
    rw [e] at this; exact this
  -- step 3: combinatorial Nullstellensatz
  classical
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun i => (Finset.range (P.degreeOf i + 1)).image (fun m : ℕ => ((p : ℚ_[p]) ^ (m + 1))))
  · intro i
    rw [Finset.card_image_of_injective, Finset.card_range]
    · omega
    · intro a b hab
      have h2 := congrArg norm hab
      simp only [norm_p_pow'] at h2
      have := pow_right_injective₀ (by have := one_lt_p (p := p); positivity)
        (ne_of_lt (pinv_lt_one (p := p))) h2
      omega
  · intro x hx
    obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (hx 0)
    have : x = ![(p : ℚ_[p]) ^ (m + 1), x 1] := by
      funext i; fin_cases i <;> simp [hm]
    rw [this]
    exact step2 (m + 1) (x 1)

end OMA.P_mo_311956

open OMA.P_mo_311956 in
theorem OMA.solution : type_of% @OMA.S_mo_311956.main := by
  intro p hp
  have part1 : ∀ x : ℚ_[p], ‖x‖ ≤ 1 →
      Summable (fun n : ℕ => (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial) ∧
      ‖OMA.S_mo_311956.lacunary p x‖ ≤ 1 :=
    fun x hx => ⟨summable_term x hx, norm_lac_le x hx⟩
  have part2 : ∀ P : MvPolynomial (Fin 2) ℚ_[p], P ≠ 0 →
      ∃ x : ℚ_[p], ‖x‖ ≤ 1 ∧ MvPolynomial.eval ![x, OMA.S_mo_311956.lacunary p x] P ≠ 0 := by
    intro P hP
    by_contra hne
    push Not at hne
    exact hP (trans P hne)
  refine ⟨part1, part2, ?_⟩
  rintro ⟨g, ⟨P, Q, hQ, hPQ⟩, hiff⟩
  have hP : P = 0 := by
    by_contra hP
    obtain ⟨x, hx, hne⟩ := part2 P hP
    apply hne
    have hz : OMA.S_mo_311956.OnUnitBidisc (p := p) ![x, OMA.S_mo_311956.lacunary p x] := by
      intro i; fin_cases i
      · simpa using hx
      · simpa using (part1 x hx).2
    rw [← hPQ _ hz, (hiff _ hz).2 (by simp), mul_zero]
  subst hP
  classical
  apply hQ
  let S0 : Finset ℚ_[p] := (Finset.range (Q.degreeOf 0 + 1)).image (fun j : ℕ => (j : ℚ_[p]))
  let L : Finset ℚ_[p] := S0.image (fun x => OMA.S_mo_311956.lacunary p x)
  let S1 : Finset ℚ_[p] :=
    ((Finset.range (Q.degreeOf 1 + 1 + L.card)).image (fun j : ℕ => (j : ℚ_[p]))) \ L
  have hinj : Function.Injective (fun j : ℕ => (j : ℚ_[p])) := Nat.cast_injective
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q (![S0, S1])
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, S0]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, S1]
      have := Finset.le_card_sdiff L
        ((Finset.range (Q.degreeOf 1 + 1 + L.card)).image (fun j : ℕ => (j : ℚ_[p])))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
      omega
  · intro z hz
    have h0 : z 0 ∈ S0 := hz 0
    have h1 : z 1 ∈ S1 := hz 1
    obtain ⟨j0, hj0r, hj0⟩ := Finset.mem_image.1 h0
    rw [Finset.mem_sdiff] at h1
    obtain ⟨h1a, hL⟩ := h1
    obtain ⟨j1, -, hj1⟩ := Finset.mem_image.1 h1a
    have hzb : OMA.S_mo_311956.OnUnitBidisc (p := p) z := by
      intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; rw [← hj0]; exact norm_natCast_le j0
      · simp only [Fin.mk_one, Fin.isValue]; rw [← hj1]; exact norm_natCast_le j1
    have hgz : g z ≠ 0 := by
      intro hg0
      apply hL
      exact Finset.mem_image.2 ⟨z 0, h0, ((hiff z hzb).1 hg0).symm⟩
    have := hPQ z hzb
    rw [map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hgz
