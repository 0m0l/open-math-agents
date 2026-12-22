import OMAStatements.S_mo_450626
-- Credit: @Oceanswave

/-!
For any threshold `c ≥ 0`, the indicators `1_{X_i ≤ c}` are i.i.d. Bernoulli random variables
with mean `1 - exp(-c)`. By the strong law of large numbers, for every positive integer `M`
and every block `j ∈ {0, …, M - 1}`, the empirical block frequencies over `[⌊jn/M⌋, ⌊(j+1)n/M⌋)`
converge almost surely to `(1 - exp(-c)) / M`.

Comparing the recursive sequence `score X s n ω` on each block against deterministic lower and
upper Euler discretizations `u s M` and `v s M` (with mesh `1 / M` and slack `1 / M^2`),
monotonicity of `score` and the `1`-Lipschitz property of `x ↦ 1 - exp(-x)` on `[0, ∞)` imply
that almost surely, for every `M ≥ 1` and all sufficiently large `n`,
`u s M M ≤ score X s n ω n ≤ v s M M` with `v s M M - u s M M ≤ 4 * exp 1 / M`.
Hence `(score X s n ω n)_n` is Cauchy almost surely, and therefore converges in `ℝ`.
-/

open Filter MeasureTheory ProbabilityTheory
open OMA.S_mo_450626 (score)

private lemma score_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    score X s n ω 0 = 0 :=
  rfl

private lemma score_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    score X s n ω (k + 1) =
      score X s n ω k + (if X k ω ≤ s + score X s n ω k then (1 : ℝ) / (n : ℝ) else 0) :=
  rfl

private lemma score_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    0 ≤ score X s n ω k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [score_succ]
    split_ifs
    · have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
      linarith
    · linarith

private lemma score_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : score X s n ω k₁ ≤ score X s n ω k₂ := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := Nat.eq_zero_of_le_zero h
    rw [hk]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle : score X s n ω k₁ ≤ score X s n ω k := ih (Nat.lt_succ_iff.mp hlt)
      rw [score_succ]
      split_ifs
      · have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
        linarith
      · linarith

private lemma score_sub_le_div {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    score X s n ω k₂ - score X s n ω k₁ ≤ ((k₂ - k₁ : ℕ) : ℝ) / (n : ℝ) := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := Nat.eq_zero_of_le_zero h
    rw [hk]
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hk1 : k₁ ≤ k := Nat.lt_succ_iff.mp hlt
      have hih := ih hk1
      have hsub : ((k + 1 - k₁ : ℕ) : ℝ) = ((k - k₁ : ℕ) : ℝ) + 1 := by
        have hnat : k + 1 - k₁ = (k - k₁) + 1 := Nat.succ_sub hk1
        rw [hnat, Nat.cast_add, Nat.cast_one]
      have hdiv : ((k + 1 - k₁ : ℕ) : ℝ) / (n : ℝ) =
          ((k - k₁ : ℕ) : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ) := by
        rw [hsub, add_div]
      rw [score_succ, hdiv]
      split_ifs
      · linarith
      · have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
        linarith

private noncomputable def indSum {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (c : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, if X i ω ≤ c then (1 : ℝ) else 0

private lemma score_sub_ge {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} {c : ℝ} (h : k₁ ≤ k₂) (hc : c ≤ score X s n ω k₁) :
    (indSum X ω (s + c) k₂ - indSum X ω (s + c) k₁) / (n : ℝ) ≤
      score X s n ω k₂ - score X s n ω k₁ := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := Nat.eq_zero_of_le_zero h
    rw [hk]
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hk1 : k₁ ≤ k := Nat.lt_succ_iff.mp hlt
      have hih := ih hk1
      have hck : c ≤ score X s n ω k := hc.trans (score_mono X s n ω hk1)
      have hsum : indSum X ω (s + c) (k + 1) =
          indSum X ω (s + c) k + (if X k ω ≤ s + c then (1 : ℝ) else 0) :=
        Finset.sum_range_succ _ k
      rw [hsum, score_succ]
      have hstep : (if X k ω ≤ s + c then (1 : ℝ) else 0) / (n : ℝ) ≤
          (if X k ω ≤ s + score X s n ω k then (1 : ℝ) / (n : ℝ) else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (by linarith))
        · rw [zero_div]
          positivity
        · exact le_of_eq (zero_div _)
      have hsplit : (indSum X ω (s + c) k + (if X k ω ≤ s + c then (1 : ℝ) else 0) -
          indSum X ω (s + c) k₁) / (n : ℝ) =
          (indSum X ω (s + c) k - indSum X ω (s + c) k₁) / (n : ℝ) +
            (if X k ω ≤ s + c then (1 : ℝ) else 0) / (n : ℝ) := by
        rw [← add_div]
        congr 1
        ring
      rw [hsplit]
      linarith

private lemma score_sub_le_of_bound {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} {d : ℝ} (h : k₁ ≤ k₂)
    (hbound : ∀ i, k₁ ≤ i → i < k₂ → score X s n ω i ≤ d) :
    score X s n ω k₂ - score X s n ω k₁ ≤
      (indSum X ω (s + d) k₂ - indSum X ω (s + d) k₁) / (n : ℝ) := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := Nat.eq_zero_of_le_zero h
    rw [hk]
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hk1 : k₁ ≤ k := Nat.lt_succ_iff.mp hlt
      have hih := ih hk1 (fun i hi1 hi2 => hbound i hi1 (Nat.lt_succ_of_lt hi2))
      have hkd : score X s n ω k ≤ d := hbound k hk1 (Nat.lt_succ_self k)
      have hsum : indSum X ω (s + d) (k + 1) =
          indSum X ω (s + d) k + (if X k ω ≤ s + d then (1 : ℝ) else 0) :=
        Finset.sum_range_succ _ k
      rw [hsum, score_succ]
      have hstep : (if X k ω ≤ s + score X s n ω k then (1 : ℝ) / (n : ℝ) else 0) ≤
          (if X k ω ≤ s + d then (1 : ℝ) else 0) / (n : ℝ) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (by linarith))
        · positivity
        · exact le_of_eq (zero_div _).symm
      have hsplit : (indSum X ω (s + d) k + (if X k ω ≤ s + d then (1 : ℝ) else 0) -
          indSum X ω (s + d) k₁) / (n : ℝ) =
          (indSum X ω (s + d) k - indSum X ω (s + d) k₁) / (n : ℝ) +
            (if X k ω ≤ s + d then (1 : ℝ) else 0) / (n : ℝ) := by
        rw [← add_div]
        congr 1
        ring
      rw [hsplit]
      linarith

private noncomputable def uSeq (s : ℝ) (M : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    max 0 (uSeq s M j + (1 / (M : ℝ)) * (1 - Real.exp (-(s + uSeq s M j))) -
      1 / ((M : ℝ) ^ 2))

private noncomputable def vSeq (s : ℝ) (M : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    vSeq s M j + (1 / (M : ℝ)) * (1 - Real.exp (-(s + vSeq s M j + 2 / (M : ℝ)))) +
      1 / ((M : ℝ) ^ 2)

private lemma uSeq_nonneg (s : ℝ) (M j : ℕ) : 0 ≤ uSeq s M j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left 0 _

private lemma vSeq_nonneg {s : ℝ} (hs : 0 ≤ s) (M j : ℕ) : 0 ≤ vSeq s M j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [vSeq]
    have h2M : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
    have hexp : Real.exp (-(s + vSeq s M j + 2 / (M : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have h1 : (0 : ℝ) ≤ (1 / (M : ℝ)) * (1 - Real.exp (-(s + vSeq s M j + 2 / (M : ℝ)))) :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ 1 / ((M : ℝ) ^ 2) := by positivity
    linarith

private lemma uSeq_le_vSeq {s : ℝ} (hs : 0 ≤ s) (M j : ℕ) : uSeq s M j ≤ vSeq s M j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [uSeq, vSeq]
    refine max_le (vSeq_nonneg hs M (j + 1)) ?_
    have h2M : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
    have hexp : Real.exp (-(s + vSeq s M j + 2 / (M : ℝ))) ≤ Real.exp (-(s + uSeq s M j)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul : (1 / (M : ℝ)) * (1 - Real.exp (-(s + uSeq s M j))) ≤
        (1 / (M : ℝ)) * (1 - Real.exp (-(s + vSeq s M j + 2 / (M : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : (0 : ℝ) ≤ 1 / ((M : ℝ) ^ 2) := by positivity
    linarith

private lemma exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : Real.exp (-a) * (1 - (b - a)) ≤ Real.exp (-b) := by
    calc Real.exp (-a) * (1 - (b - a))
        ≤ Real.exp (-a) * Real.exp (-(b - a)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
      _ = Real.exp (-a + -(b - a)) := (Real.exp_add (-a) (-(b - a))).symm
      _ = Real.exp (-b) := by congr 1; ring
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

private lemma vSeq_sub_uSeq_le {s : ℝ} (hs : 0 ≤ s) (M j : ℕ) :
    vSeq s M j - uSeq s M j ≤ (4 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
  induction j with
  | zero =>
    dsimp only [uSeq, vSeq]
    simp
  | succ j ih =>
    have hu_ge : uSeq s M j + (1 / (M : ℝ)) * (1 - Real.exp (-(s + uSeq s M j))) -
        1 / ((M : ℝ) ^ 2) ≤ uSeq s M (j + 1) :=
      le_max_right 0 _
    have hdiff_exp : Real.exp (-(s + uSeq s M j)) -
        Real.exp (-(s + vSeq s M j + 2 / (M : ℝ))) ≤
        (vSeq s M j - uSeq s M j) + 2 / (M : ℝ) := by
      have ha : 0 ≤ s + uSeq s M j := by linarith [uSeq_nonneg s M j]
      have hab : s + uSeq s M j ≤ s + vSeq s M j + 2 / (M : ℝ) := by
        have huv := uSeq_le_vSeq hs M j
        have h2 : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
        linarith
      have h := exp_neg_sub_le ha hab
      linarith
    have hmul : (1 / (M : ℝ)) * (Real.exp (-(s + uSeq s M j)) -
        Real.exp (-(s + vSeq s M j + 2 / (M : ℝ)))) ≤
        (1 / (M : ℝ)) * ((vSeq s M j - uSeq s M j) + 2 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiff_exp (by positivity)
    have hstep : vSeq s M (j + 1) - uSeq s M (j + 1) ≤
        (1 + 1 / (M : ℝ)) * (vSeq s M j - uSeq s M j) + 4 / ((M : ℝ) ^ 2) := by
      dsimp only [vSeq]
      have halg : (1 / (M : ℝ)) * (2 / (M : ℝ)) + 2 * (1 / ((M : ℝ) ^ 2)) =
          4 / ((M : ℝ) ^ 2) := by ring
      linarith
    have hmul_ih : (1 + 1 / (M : ℝ)) * (vSeq s M j - uSeq s M j) ≤
        (1 + 1 / (M : ℝ)) * ((4 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hid : (1 + 1 / (M : ℝ)) * ((4 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1)) +
        4 / ((M : ℝ) ^ 2) = (4 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ (j + 1) - 1) := by
      ring
    linarith

private lemma one_add_div_pow_le_exp {M : ℕ} (hM : 0 < M) :
    (1 + 1 / (M : ℝ)) ^ M ≤ Real.exp 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (M : ℝ))]
  calc (1 + 1 / (M : ℝ)) ^ M
      ≤ (Real.exp (1 / (M : ℝ))) ^ M := pow_le_pow_left₀ (by positivity) h1 M
    _ = Real.exp ((M : ℝ) * (1 / (M : ℝ))) := (Real.exp_nat_mul (1 / (M : ℝ)) M).symm
    _ = Real.exp 1 := by congr 1; rw [mul_one_div, div_self hMpos.ne']

private lemma slln_ind {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hXmeas : ∀ k, Measurable (X k)) (hiIndep : iIndepFun X μ)
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hTail : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (μ {ω | x < X k ω}).toReal = Real.exp (-x))
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => indSum X ω c m / (m : ℝ)) atTop
      (nhds (1 - Real.exp (-c))) := by
  let g : ℝ → ℝ := Set.indicator (Set.Iic c) (fun _ => (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  let Y : ℕ → Ω → ℝ := fun k => g ∘ X k
  have hA_meas : MeasurableSet (X 0 ⁻¹' Set.Iic c) := hXmeas 0 measurableSet_Iic
  have hY0_eq : Y 0 = (X 0 ⁻¹' Set.Iic c).indicator (fun _ : Ω => (1 : ℝ)) := by
    ext ω
    by_cases h : X 0 ω ∈ Set.Iic c <;> simp [Y, g, h]
  have hY0_int : Integrable (Y 0) μ := by
    rw [hY0_eq]
    exact (MeasureTheory.integrable_indicator_iff hA_meas).mpr
      (integrable_const (1 : ℝ)).integrableOn
  have hY_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Y) := fun i j hij =>
    (hiIndep.indepFun hij).comp hg_meas hg_meas
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := fun k =>
    (hIdent k).comp hg_meas
  have hY0_integral : ∫ ω, Y 0 ω ∂μ = 1 - Real.exp (-c) := by
    rw [hY0_eq, integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one, Measure.real_def]
    have hcompl : X 0 ⁻¹' Set.Iic c = {ω | c < X 0 ω}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hgt_meas : MeasurableSet {ω | c < X 0 ω} := hXmeas 0 measurableSet_Ioi
    rw [hcompl, prob_compl_eq_one_sub hgt_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hTail 0 c hc]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY0_int hY_indep hY_ident
  rw [hY0_integral] at hslln
  filter_upwards [hslln] with ω hω
  have hfun : (fun m : ℕ => (∑ i ∈ Finset.range m, Y i ω) / (m : ℝ)) =
      (fun m : ℕ => indSum X ω c m / (m : ℝ)) := by
    ext m
    simp only [indSum, Y, g, Function.comp_apply, Set.indicator_apply, Set.mem_Iic]
  rwa [hfun] at hω

private lemma prefix_tendsto {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (c p : ℝ)
    (hω : Tendsto (fun m : ℕ => indSum X ω c m / (m : ℝ)) atTop (nhds p))
    {M : ℕ} (hM : 0 < M) (j : ℕ) :
    Tendsto (fun n : ℕ => indSum X ω c (j * n / M) / (n : ℝ)) atTop
      (nhds (((j : ℝ) / (M : ℝ)) * p)) := by
  by_cases hj : j = 0
  · subst hj
    have hzero : (fun n : ℕ => indSum X ω c (0 * n / M) / (n : ℝ)) = fun _ => (0 : ℝ) := by
      ext n
      simp [indSum]
    rw [hzero]
    have hrhs : ((0 : ℕ) : ℝ) / (M : ℝ) * p = 0 := by simp
    rw [hrhs]
    exact tendsto_const_nhds
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiv_top : Tendsto (fun n : ℕ => j * n / M) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨M * b, fun n hn => ?_⟩
      rw [Nat.le_div_iff_mul_le hM]
      have h1 : 1 * (M * b) ≤ j * n := Nat.mul_le_mul hjpos hn
      rw [one_mul, mul_comm M b] at h1
      exact h1
    have h1 : Tendsto (fun n : ℕ => indSum X ω c (j * n / M) / ((j * n / M : ℕ) : ℝ))
        atTop (nhds p) :=
      hω.comp hdiv_top
    have h2 : Tendsto (fun n : ℕ => ((j * n / M : ℕ) : ℝ) / (n : ℝ)) atTop
        (nhds ((j : ℝ) / (M : ℝ))) := by
      have hlow : Tendsto (fun n : ℕ => (j : ℝ) / (M : ℝ) - 1 / (n : ℝ)) atTop
          (nhds ((j : ℝ) / (M : ℝ))) := by
        have hsub := tendsto_const_nhds (x := (j : ℝ) / (M : ℝ)) |>.sub
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
        rwa [sub_zero] at hsub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt : j * n ≤ (j * n / M + 1) * M := by
          have ha := Nat.div_add_mod (j * n) M
          have hb := Nat.mod_lt (j * n) hM
          nlinarith
        have hltR : (j : ℝ) * (n : ℝ) ≤ (((j * n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
          exact_mod_cast hlt
        have hdiv : (j : ℝ) / (M : ℝ) ≤ (((j * n / M : ℕ) : ℝ) + 1) / (n : ℝ) :=
          (div_le_div_iff₀ hMpos hn_pos).mpr hltR
        linarith [add_div ((j * n / M : ℕ) : ℝ) 1 (n : ℝ)]
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hleR : ((j * n / M : ℕ) : ℝ) * (M : ℝ) ≤ (j : ℝ) * (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (j * n) M
        exact (div_le_div_iff₀ hn_pos hMpos).mpr hleR
    have hprod : Tendsto (fun n : ℕ =>
        (indSum X ω c (j * n / M) / ((j * n / M : ℕ) : ℝ)) *
          (((j * n / M : ℕ) : ℝ) / (n : ℝ))) atTop (nhds (((j : ℝ) / (M : ℝ)) * p)) := by
      have hm := h1.mul h2
      rwa [mul_comm p ((j : ℝ) / (M : ℝ))] at hm
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    have hle_jn : M ≤ j * n := by
      have h1 : 1 * M ≤ j * n := Nat.mul_le_mul hjpos hn
      rwa [one_mul] at h1
    have hpos : 0 < j * n / M := Nat.div_pos hle_jn hM
    have hne : ((j * n / M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    exact div_mul_div_cancel₀ hne

private lemma block_tendsto {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (c p : ℝ)
    (hω : Tendsto (fun m : ℕ => indSum X ω c m / (m : ℝ)) atTop (nhds p))
    {M : ℕ} (hM : 0 < M) (j : ℕ) :
    Tendsto (fun n : ℕ =>
        (indSum X ω c ((j + 1) * n / M) - indSum X ω c (j * n / M)) / (n : ℝ))
      atTop (nhds ((1 / (M : ℝ)) * p)) := by
  have h1 := prefix_tendsto X ω c p hω hM (j + 1)
  have h2 := prefix_tendsto X ω c p hω hM j
  have hsub := h1.sub h2
  have hlim : (((j + 1 : ℕ) : ℝ) / (M : ℝ)) * p - ((j : ℝ) / (M : ℝ)) * p =
      (1 / (M : ℝ)) * p := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hlim] at hsub
  refine hsub.congr fun n => ?_
  exact (sub_div _ _ _).symm

private lemma block_len_div_le {M j n : ℕ} (hM : 0 < M) (hMn : M ≤ n) :
    (((j + 1) * n / M - j * n / M : ℕ) : ℝ) / (n : ℝ) ≤ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMn)
  have hab : j * n / M ≤ (j + 1) * n / M := Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
  have ha_lt : j * n < (j * n / M) * M + M := by
    have h1 := Nat.div_add_mod (j * n) M
    have h2 := Nat.mod_lt (j * n) hM
    rw [mul_comm M (j * n / M)] at h1
    omega
  have hb_le : ((j + 1) * n / M) * M ≤ (j + 1) * n := Nat.div_mul_le_self ((j + 1) * n) M
  have hsub_mul : ((j + 1) * n / M - j * n / M) * M + (j * n / M) * M =
      ((j + 1) * n / M) * M := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  have hnat : ((j + 1) * n / M - j * n / M) * M ≤ 2 * n := by
    have hmul : (j + 1) * n = j * n + n := by ring
    omega
  have hR : (((j + 1) * n / M - j * n / M : ℕ) : ℝ) * (M : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast hnat
  exact (div_le_div_iff₀ hn_pos hMpos).mpr hR

theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω _ μ _ X hXmeas hiIndep hIdent hTail s hs
  have hall : ∀ᵐ ω ∂μ, ∀ (M j : ℕ),
      Tendsto (fun m : ℕ => indSum X ω (s + uSeq s (M + 1) j) m / (m : ℝ)) atTop
        (nhds (1 - Real.exp (-(s + uSeq s (M + 1) j)))) ∧
      Tendsto (fun m : ℕ =>
          indSum X ω (s + vSeq s (M + 1) j + 2 / ((M + 1 : ℕ) : ℝ)) m / (m : ℝ)) atTop
        (nhds (1 - Real.exp (-(s + vSeq s (M + 1) j + 2 / ((M + 1 : ℕ) : ℝ))))) := by
    rw [ae_all_iff]
    intro M
    rw [ae_all_iff]
    intro j
    have hc1 : 0 ≤ s + uSeq s (M + 1) j := by linarith [uSeq_nonneg s (M + 1) j]
    have hc2 : 0 ≤ s + vSeq s (M + 1) j + 2 / ((M + 1 : ℕ) : ℝ) := by
      have hv := vSeq_nonneg hs (M + 1) j
      have h2 : (0 : ℝ) ≤ 2 / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith
    exact (slln_ind μ X hXmeas hiIndep hIdent hTail hc1).and
      (slln_ind μ X hXmeas hiIndep hIdent hTail hc2)
  filter_upwards [hall] with ω hω
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (4 * Real.exp 1 / ε)
  have hMpos : 0 < M + 1 := Nat.succ_pos M
  have hMposR : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hMpos
  have hev_blocks : ∀ᶠ n : ℕ in atTop, M + 1 ≤ n ∧ ∀ j : Fin (M + 1),
      (1 / ((M + 1 : ℕ) : ℝ)) * (1 - Real.exp (-(s + uSeq s (M + 1) j.val))) -
        1 / (((M + 1 : ℕ) : ℝ) ^ 2) ≤
        (indSum X ω (s + uSeq s (M + 1) j.val) ((j.val + 1) * n / (M + 1)) -
          indSum X ω (s + uSeq s (M + 1) j.val) (j.val * n / (M + 1))) / (n : ℝ) ∧
      (indSum X ω (s + vSeq s (M + 1) j.val + 2 / ((M + 1 : ℕ) : ℝ))
          ((j.val + 1) * n / (M + 1)) -
        indSum X ω (s + vSeq s (M + 1) j.val + 2 / ((M + 1 : ℕ) : ℝ))
          (j.val * n / (M + 1))) / (n : ℝ) ≤
        (1 / ((M + 1 : ℕ) : ℝ)) *
          (1 - Real.exp (-(s + vSeq s (M + 1) j.val + 2 / ((M + 1 : ℕ) : ℝ)))) +
          1 / (((M + 1 : ℕ) : ℝ) ^ 2) := by
    refine (Filter.eventually_ge_atTop (M + 1)).and ?_
    rw [Filter.eventually_all]
    intro j
    have hlow_t := block_tendsto X ω (s + uSeq s (M + 1) j.val)
      (1 - Real.exp (-(s + uSeq s (M + 1) j.val))) (hω M j.val).1 hMpos j.val
    have hhigh_t := block_tendsto X ω
      (s + vSeq s (M + 1) j.val + 2 / ((M + 1 : ℕ) : ℝ))
      (1 - Real.exp (-(s + vSeq s (M + 1) j.val + 2 / ((M + 1 : ℕ) : ℝ))))
      (hω M j.val).2 hMpos j.val
    have hsq_pos : (0 : ℝ) < 1 / (((M + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hlow_ev := hlow_t.eventually (Ioi_mem_nhds (sub_lt_self _ hsq_pos))
    have hhigh_ev := hhigh_t.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hsq_pos))
    filter_upwards [hlow_ev, hhigh_ev] with n hn1 hn2
    exact ⟨le_of_lt hn1, le_of_lt hn2⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_blocks
  have htrap : ∀ n ≥ N,
      uSeq s (M + 1) (M + 1) ≤ score X s n ω n ∧
      score X s n ω n ≤ vSeq s (M + 1) (M + 1) := by
    intro n hn
    obtain ⟨hMn, hblk⟩ := hN n hn
    have hind : ∀ j ≤ M + 1,
        uSeq s (M + 1) j ≤ score X s n ω (j * n / (M + 1)) ∧
        score X s n ω (j * n / (M + 1)) ≤ vSeq s (M + 1) j := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [uSeq, vSeq, score_zero]
      | succ j ih =>
        intro hjle
        have hjlt : j < M + 1 := Nat.lt_of_succ_le hjle
        obtain ⟨hu_j, hv_j⟩ := ih (Nat.le_of_lt hjlt)
        obtain ⟨hlow_j, hhigh_j⟩ := hblk ⟨j, hjlt⟩
        have hk_le : j * n / (M + 1) ≤ (j + 1) * n / (M + 1) :=
          Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
        constructor
        · dsimp only [uSeq]
          refine max_le (score_nonneg X s n ω _) ?_
          have hge := score_sub_ge X s n ω hk_le hu_j
          linarith
        · dsimp only [vSeq]
          have hlen := block_len_div_le (M := M + 1) (j := j) (n := n) hMpos hMn
          have hbound : ∀ i, j * n / (M + 1) ≤ i → i < (j + 1) * n / (M + 1) →
              score X s n ω i ≤ vSeq s (M + 1) j + 2 / ((M + 1 : ℕ) : ℝ) := by
            intro i hi1 hi2
            have hstep := score_sub_le_div X s n ω hi1
            have hle_diff : ((i - j * n / (M + 1) : ℕ) : ℝ) / (n : ℝ) ≤
                (((j + 1) * n / (M + 1) - j * n / (M + 1) : ℕ) : ℝ) / (n : ℝ) := by
              have hnat : i - j * n / (M + 1) ≤ (j + 1) * n / (M + 1) - j * n / (M + 1) :=
                Nat.sub_le_sub_right (Nat.le_of_lt hi2) _
              exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
            linarith
          have hle := score_sub_le_of_bound X s n ω hk_le hbound
          have hadd_eq : s + (vSeq s (M + 1) j + 2 / ((M + 1 : ℕ) : ℝ)) =
              s + vSeq s (M + 1) j + 2 / ((M + 1 : ℕ) : ℝ) := by ring
          rw [hadd_eq] at hle
          linarith
    have hfull := hind (M + 1) le_rfl
    rwa [Nat.mul_div_cancel_left n hMpos] at hfull
  refine ⟨N, fun m hm n hn => ?_⟩
  obtain ⟨hum, hvm⟩ := htrap m hm
  obtain ⟨hun, hvn⟩ := htrap n hn
  have hgap : vSeq s (M + 1) (M + 1) - uSeq s (M + 1) (M + 1) < ε := by
    have h1 := vSeq_sub_uSeq_le hs (M + 1) (M + 1)
    have h2 := one_add_div_pow_le_exp hMpos
    have h3 : (4 / ((M + 1 : ℕ) : ℝ)) * ((1 + 1 / ((M + 1 : ℕ) : ℝ)) ^ (M + 1) - 1) ≤
        4 * Real.exp 1 / ((M + 1 : ℕ) : ℝ) := by
      have hmul : (4 / ((M + 1 : ℕ) : ℝ)) * ((1 + 1 / ((M + 1 : ℕ) : ℝ)) ^ (M + 1) - 1) ≤
          (4 / ((M + 1 : ℕ) : ℝ)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show (4 / ((M + 1 : ℕ) : ℝ)) * Real.exp 1 =
        4 * Real.exp 1 / ((M + 1 : ℕ) : ℝ) by ring]
    have h4 : 4 * Real.exp 1 / ((M + 1 : ℕ) : ℝ) < ε := by
      have hM1 : 4 * Real.exp 1 / ε < ((M + 1 : ℕ) : ℝ) := by
        have hcast : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        linarith
      have hmul := (div_lt_iff₀ hε).mp hM1
      exact (div_lt_iff₀ hMposR).mpr (by linarith)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩
