import OMAStatements.S_mo_395826

open OMA.S_mo_395826

lemma cp_norm_cos_sub_one_le (w : ℂ) (h : ‖w‖ ≤ 1) : ‖Complex.cos w - 1‖ ≤ ‖w‖ ^ 2 := by
  have h1 := Complex.cos_bound h
  have h2 : Complex.cos w - 1 = (Complex.cos w - (1 - w ^ 2 / 2)) - w ^ 2 / 2 := by ring
  rw [h2]
  have h0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hs : ‖w‖ ^ 2 ≤ 1 := by nlinarith
  have h3 : ‖w ^ 2 / 2‖ = ‖w‖ ^ 2 / 2 := by simp [norm_pow]
  calc ‖(Complex.cos w - (1 - w ^ 2 / 2)) - w ^ 2 / 2‖
      ≤ ‖Complex.cos w - (1 - w ^ 2 / 2)‖ + ‖w ^ 2 / 2‖ := norm_sub_le _ _
    _ ≤ ‖w‖ ^ 4 * (5 / 96) + ‖w‖ ^ 2 / 2 := by rw [h3]; gcongr
    _ ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]

lemma cp_summable_T : Summable (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma cp_multipliable (z : ℂ) :
    Multipliable (fun n : ℕ => Complex.cos (z / (2 * (n : ℂ) + 1))) := by
  have key : Summable (fun n : ℕ => ‖Complex.cos (z / (2 * (n : ℂ) + 1)) - 1‖) := by
    have hs : Summable (fun n : ℕ => ‖z‖ ^ 2 * (1 / (2 * (n : ℝ) + 1) ^ 2)) :=
      cp_summable_T.mul_left _
    refine Summable.of_norm_bounded_eventually hs ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨⌈‖z‖⌉₊, fun n hn => ?_⟩
    have hnn : ‖z‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hm : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hcast : (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hw : ‖z / (2 * (n : ℂ) + 1)‖ = ‖z‖ / (2 * (n : ℝ) + 1) := by
      rw [norm_div, hcast, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have hw1 : ‖z / (2 * (n : ℂ) + 1)‖ ≤ 1 := by
      rw [hw, div_le_one hm]; linarith
    have := cp_norm_cos_sub_one_le _ hw1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖Complex.cos (z / (2 * (n : ℂ) + 1)) - 1‖ ≤ ‖z / (2 * (n : ℂ) + 1)‖ ^ 2 := this
      _ = ‖z‖ ^ 2 * (1 / (2 * (n : ℝ) + 1) ^ 2) := by rw [hw]; field_simp
  have := multipliable_one_add_of_summable (f := fun n : ℕ =>
    Complex.cos (z / (2 * (n : ℂ) + 1)) - 1) key
  simpa using this

lemma cp_norm_cos_sq (a b : ℝ) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.cos a ^ 2 * Real.cosh b ^ 2 + Real.sin a ^ 2 * Real.sinh b ^ 2 := by
  rw [Complex.cos_add_mul_I]
  have : Complex.cos (a : ℂ) * Complex.cosh (b : ℂ) - Complex.sin (a : ℂ) * Complex.sinh (b : ℂ) * Complex.I
      = ((Real.cos a * Real.cosh b : ℝ) : ℂ) + ((-(Real.sin a * Real.sinh b) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

lemma cp_norm_cos_le_cosh (a b : ℝ) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ Real.cosh b := by
  have h := cp_norm_cos_sq a b
  have hc : 0 < Real.cosh b := Real.cosh_pos b
  refine (sq_le_sq₀ (norm_nonneg _) hc.le).1 ?_
  rw [h]
  nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a), Real.cosh_sq b, sq_nonneg (Real.sinh b)]

lemma cp_norm_cos_window (a b q : ℝ) (hq : |Real.cos a| ≤ q) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 ≤ q ^ 2 * Real.cosh b ^ 2 + Real.sinh b ^ 2 := by
  rw [cp_norm_cos_sq]
  have h1 : Real.cos a ^ 2 ≤ q ^ 2 := by
    have := sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2
    simpa using this
  have h2 : Real.sin a ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]
  have h3 : 0 ≤ Real.cosh b ^ 2 := sq_nonneg _
  have h4 : 0 ≤ Real.sinh b ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_right h2 h4]

lemma cp_abs_cos_le (t : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ 2) : |Real.cos t| ≤ Real.cos 1 := by
  have hpi := Real.pi_gt_three
  have hA : Real.cos t ≤ Real.cos 1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h1
  have hB : Real.cos (Real.pi - t) ≤ Real.cos 1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at hB
  exact abs_le.2 ⟨by linarith, hA⟩

lemma cp_delta (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, |b| < δ →
      q ^ 2 * Real.cosh b ^ 2 + Real.sinh b ^ 2 < ((1 + q) / 2) ^ 2 := by
  have hc : Continuous (fun b : ℝ => q ^ 2 * Real.cosh b ^ 2 + Real.sinh b ^ 2) := by
    have h1 := Real.continuous_cosh
    have h2 := Real.continuous_sinh
    fun_prop
  have h0 : (fun b : ℝ => q ^ 2 * Real.cosh b ^ 2 + Real.sinh b ^ 2) 0 < ((1 + q) / 2) ^ 2 := by
    simp only [Real.cosh_zero, Real.sinh_zero]
    nlinarith
  have hev := hc.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun b hb => ?_⟩
  have := hε' (y := b) (by rwa [Real.dist_eq, sub_zero])
  exact this

lemma cp_window (X : ℝ) (hX : 6 ≤ X) :
    ∃ S : Finset ℕ, X / 4 - 3 / 2 ≤ (S.card : ℝ) ∧
      ∀ n ∈ S, 2 * (n : ℝ) + 1 ≤ X ∧ X / 2 ≤ 2 * (n : ℝ) + 1 := by
  have hX0 : 0 ≤ X := by linarith
  set a : ℕ := ⌈X / 4⌉₊ with ha
  set b : ℕ := ⌊(X - 1) / 2⌋₊ with hb
  have ha1 : (a : ℝ) < X / 4 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb1 : (X - 1) / 2 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hab : a ≤ b + 1 := by
    have : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.cast_lt.1 this).le
  refine ⟨Finset.Icc a b, ?_, ?_⟩
  · rw [Nat.card_Icc, Nat.cast_sub hab]
    push_cast
    linarith
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : X / 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn.1)
    have h2 : (n : ℝ) ≤ (X - 1) / 2 :=
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (b : ℝ)).trans (Nat.floor_le (by linarith))
    constructor <;> linarith

lemma cp_prod_bound (f : ℕ → ℂ) (hf : Multipliable f) (S : Finset ℕ) (q : ℝ) (g : ℕ → ℝ) (G : ℝ)
    (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, ‖f n‖ ≤ Real.exp (g n))
    (hS : ∀ n ∈ S, ‖f n‖ ≤ q) (hq : 0 ≤ q)
    (hG : ∀ N, ∑ n ∈ Finset.range N, g n ≤ G) :
    ‖∏' n, f n‖ ≤ q ^ S.card * Real.exp G := by
  have ht := hf.hasProd.tendsto_prod_nat
  have ht2 := ht.norm
  refine le_of_tendsto ht2 ?_
  filter_upwards [Filter.eventually_ge_atTop (S.sup id + 1)] with N hN
  have hSN : S ⊆ Finset.range N := by
    intro n hn
    have : n ≤ S.sup id := Finset.le_sup (f := id) hn
    simp only [Finset.mem_range]
    omega
  rw [norm_prod, ← Finset.prod_sdiff hSN, mul_comm]
  have e1 : ∏ n ∈ S, ‖f n‖ ≤ q ^ S.card := by
    calc ∏ n ∈ S, ‖f n‖ ≤ ∏ _n ∈ S, q :=
          Finset.prod_le_prod (fun n _ => norm_nonneg _) hS
      _ = q ^ S.card := by simp
  have e2 : ∏ n ∈ Finset.range N \ S, ‖f n‖ ≤ Real.exp G := by
    calc ∏ n ∈ Finset.range N \ S, ‖f n‖ ≤ ∏ n ∈ Finset.range N \ S, Real.exp (g n) :=
          Finset.prod_le_prod (fun n _ => norm_nonneg _) (fun n _ => hg n)
      _ = Real.exp (∑ n ∈ Finset.range N \ S, g n) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp G := by
          apply Real.exp_le_exp.2
          refine le_trans ?_ (hG N)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun n _ _ => hg0 n)
  exact mul_le_mul e1 e2 (Finset.prod_nonneg (fun n _ => norm_nonneg _)) (pow_nonneg hq _)

noncomputable def cpQ : ℝ := (1 + Real.cos 1) / 2

noncomputable def cpC : ℝ := -Real.log cpQ / 4

lemma cp_cos1_lt : Real.cos 1 < 1 := by
  have := Real.cos_one_le
  linarith

lemma cp_Q_pos : 0 < cpQ := by
  have := Real.cos_one_pos
  unfold cpQ; linarith

lemma cp_Q_lt : cpQ < 1 := by
  have := cp_cos1_lt
  unfold cpQ; linarith

lemma cp_C_pos : 0 < cpC := by
  have := Real.log_neg cp_Q_pos cp_Q_lt
  unfold cpC; linarith

lemma cp_key (y : ℝ) : ∃ C : ℝ, ∀ x : ℝ,
    ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-cpC * |x|) := by
  obtain ⟨δ, hδ, hδb⟩ := cp_delta (Real.cos 1) Real.cos_one_pos.le cp_cos1_lt
  set T : ℝ := ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2 with hT
  set G : ℝ := y ^ 2 / 2 * T with hGdef
  set X0 : ℝ := max 6 (2 * |y| / δ + 1) with hX0
  have hC := cp_C_pos
  have hlogQ := Real.log_neg cp_Q_pos cp_Q_lt
  refine ⟨Real.exp (G + cpC * X0) + Real.exp (G - 3 / 2 * Real.log cpQ), fun x => ?_⟩
  set f : ℕ → ℂ := fun n => Complex.cos (((x : ℂ) + (y : ℂ) * Complex.I) / (2 * (n : ℂ) + 1)) with hf
  have hmult : Multipliable f := cp_multipliable _
  have hFeq : F ((x : ℂ) + (y : ℂ) * Complex.I) = ∏' n, f n := rfl
  rw [hFeq]
  have hm : ∀ n : ℕ, (0 : ℝ) < 2 * (n : ℝ) + 1 := fun n => by positivity
  have hfeq : ∀ n : ℕ, f n = Complex.cos (((x / (2 * (n : ℝ) + 1) : ℝ) : ℂ) +
      ((y / (2 * (n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
    intro n
    simp only [hf]
    congr 1
    have : (2 * (n : ℂ) + 1) ≠ 0 := by
      have := (hm n).ne'
      exact_mod_cast this
    push_cast
    field_simp
  set g : ℕ → ℝ := fun n => y ^ 2 / 2 * (1 / (2 * (n : ℝ) + 1) ^ 2) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; positivity
  have hgb : ∀ n, ‖f n‖ ≤ Real.exp (g n) := by
    intro n
    rw [hfeq n]
    refine (cp_norm_cos_le_cosh _ _).trans ((Real.cosh_le_exp_half_sq _).trans ?_)
    apply le_of_eq
    congr 1
    simp only [hg]
    field_simp
  have hG : ∀ N, ∑ n ∈ Finset.range N, g n ≤ G := by
    intro N
    have : ∑ n ∈ Finset.range N, g n = y ^ 2 / 2 * ∑ n ∈ Finset.range N, 1 / (2 * (n : ℝ) + 1) ^ 2 := by
      simp only [hg]; rw [Finset.mul_sum]
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact cp_summable_T.sum_le_tsum _ (fun n _ => by positivity)
  have hGnn : 0 ≤ G := by
    have : 0 ≤ T := tsum_nonneg (fun n => by positivity)
    positivity
  by_cases hcase : |x| < X0
  · have h1 := cp_prod_bound f hmult ∅ 0 g G hg0 hgb (by simp) le_rfl hG
    simp only [Finset.card_empty, pow_zero, one_mul] at h1
    refine h1.trans ?_
    have e1 : Real.exp G ≤ Real.exp (G + cpC * X0) * Real.exp (-cpC * |x|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    have e2 : 0 ≤ Real.exp (G - 3 / 2 * Real.log cpQ) * Real.exp (-cpC * |x|) :=
      by positivity
    nlinarith
  · push Not at hcase
    have hX6 : 6 ≤ |x| := (le_max_left _ _).trans hcase
    have hXδ : 2 * |y| / δ + 1 ≤ |x| := (le_max_right _ _).trans hcase
    obtain ⟨S, hSc, hSn⟩ := cp_window |x| hX6
    have hS : ∀ n ∈ S, ‖f n‖ ≤ cpQ := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := hSn n hn
      have hmn := hm n
      rw [hfeq n]
      have ht1 : 1 ≤ |x / (2 * (n : ℝ) + 1)| := by
        rw [abs_div, abs_of_pos hmn, le_div_iff₀ hmn]; linarith
      have ht2 : |x / (2 * (n : ℝ) + 1)| ≤ 2 := by
        rw [abs_div, abs_of_pos hmn, div_le_iff₀ hmn]; linarith
      have hcos : |Real.cos (x / (2 * (n : ℝ) + 1))| ≤ Real.cos 1 := by
        have := cp_abs_cos_le _ ht1 ht2
        rwa [Real.cos_abs] at this
      have hb : |y / (2 * (n : ℝ) + 1)| < δ := by
        rw [abs_div, abs_of_pos hmn, div_lt_iff₀ hmn]
        have h3 : 2 * |y| < δ * |x| := by
          have := (div_lt_iff₀ hδ).1 (show 2 * |y| / δ < |x| by linarith)
          linarith
        nlinarith [abs_nonneg y]
      have hsq := (cp_norm_cos_window _ (y / (2 * (n : ℝ) + 1)) _ hcos).trans_lt (hδb _ hb)
      have hq0 : 0 ≤ (1 + Real.cos 1) / 2 := by
        have := Real.cos_one_pos; linarith
      exact (sq_le_sq₀ (norm_nonneg _) hq0).1 hsq.le
    have h1 := cp_prod_bound f hmult S cpQ g G hg0 hgb hS cp_Q_pos.le hG
    refine h1.trans ?_
    have e1 : cpQ ^ S.card ≤ Real.exp ((|x| / 4 - 3 / 2) * Real.log cpQ) := by
      rw [← Real.exp_log (cp_Q_pos), ← Real.exp_nat_mul] 
      apply Real.exp_le_exp.2
      rw [Real.log_exp]
      nlinarith
    have e2 : Real.exp ((|x| / 4 - 3 / 2) * Real.log cpQ) * Real.exp G =
        Real.exp (G - 3 / 2 * Real.log cpQ) * Real.exp (-cpC * |x|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold cpC
      ring
    have e3 : 0 ≤ Real.exp (G + cpC * X0) * Real.exp (-cpC * |x|) := by positivity
    calc cpQ ^ S.card * Real.exp G ≤ Real.exp ((|x| / 4 - 3 / 2) * Real.log cpQ) * Real.exp G :=
          mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
      _ = Real.exp (G - 3 / 2 * Real.log cpQ) * Real.exp (-cpC * |x|) := e2
      _ ≤ _ := by nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_395826.main :=
  ⟨cp_multipliable, cpC, cp_C_pos, cp_key⟩
