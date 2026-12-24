import OMAStatements.S_mo_93059
import Mathlib

open UpperHalfPlane ModularForm Filter Topology ArithmeticFunction OMA.S_mo_93059
open scoped ModularForm MatrixGroups ArithmeticFunction.sigma

private lemma norm_one_sub_pow_sub_one_le (r : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) ^ r - 1‖ ≤ ((2 : ℝ) ^ r - 1) * ‖w‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1w : ‖1 - w‖ ≤ 2 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by simp [hw]
        _ = 2 := by norm_num
    have hstep : (1 - w) ^ (r + 1) - 1 = (1 - w) * ((1 - w) ^ r - 1) - w := by ring
    rw [hstep]
    calc ‖(1 - w) * ((1 - w) ^ r - 1) - w‖
        ≤ ‖1 - w‖ * ‖(1 - w) ^ r - 1‖ + ‖w‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 2 * (((2 : ℝ) ^ r - 1) * ‖w‖) + ‖w‖ := by
          have hnn : 0 ≤ ‖(1 - w) ^ r - 1‖ := norm_nonneg _
          exact add_le_add (mul_le_mul h1w ih hnn (by norm_num)) le_rfl
      _ = ((2 : ℝ) ^ (r + 1) - 1) * ‖w‖ := by rw [pow_succ']; ring

private lemma norm_finset_prod_sub_one_le (s : Finset ℕ) (a : ℕ → ℂ) (b : ℕ → ℝ)
    (hb : ∀ i ∈ s, ‖a i - 1‖ ≤ b i) (hb0 : ∀ i ∈ s, 0 ≤ b i) :
    ‖∏ i ∈ s, a i - 1‖ ≤ Real.exp (∑ i ∈ s, b i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hbj : 0 ≤ b j := hb0 j (Finset.mem_insert_self j s)
    have h1 : ‖a j - 1‖ ≤ b j := hb j (Finset.mem_insert_self j s)
    have h2 : ‖∏ i ∈ s, a i - 1‖ ≤ Real.exp (∑ i ∈ s, b i) - 1 :=
      ih (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hb0 i (Finset.mem_insert_of_mem hi))
    have hprod_le : ‖a j‖ ≤ Real.exp (b j) := by
      have : ‖a j‖ ≤ 1 + ‖a j - 1‖ := by
        calc ‖a j‖ = ‖(a j - 1) + 1‖ := by ring_nf
          _ ≤ ‖a j - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = 1 + ‖a j - 1‖ := by simp [add_comm]
      have hexp : 1 + b j ≤ Real.exp (b j) := by linarith [Real.add_one_le_exp (b j)]
      linarith
    have hstep : ∏ i ∈ insert j s, a i - 1 = a j * (∏ i ∈ s, a i - 1) + (a j - 1) := by
      rw [Finset.prod_insert hj]; ring
    rw [hstep, Finset.sum_insert hj, Real.exp_add]
    calc ‖a j * (∏ i ∈ s, a i - 1) + (a j - 1)‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - 1‖ + ‖a j - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ Real.exp (b j) * (Real.exp (∑ i ∈ s, b i) - 1) + b j :=
          add_le_add (mul_le_mul hprod_le h2 (norm_nonneg _) (Real.exp_pos _).le) h1
      _ ≤ Real.exp (b j) * Real.exp (∑ i ∈ s, b i) - 1 := by
          have := Real.add_one_le_exp (b j); linarith

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  have := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; exact ht1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    abs_of_nonneg ht0, Nat.factorial_two, Nat.cast_ofNat] at this
  have h1 := (abs_le.mp this).2
  nlinarith

private lemma powerSeries_coeff_zero_of_isBigO {g : ℂ → ℂ} {c : ℕ → ℂ} {r : ENNReal}
    (hpos : 0 < r) (hs : ∀ y : ℂ, (‖y‖₊ : ENNReal) < r → HasSum (fun m : ℕ ↦ c m * y ^ m) (g y))
    {N : ℕ} (hO : g =O[𝓝 0] (fun q : ℂ ↦ ‖q‖ ^ (N + 1))) :
    ∀ k ≤ N, c k = 0 := by
  -- Strong induction on k ≤ N
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hprev : ∀ j < k, c j = 0 := fun j hj ↦ ih j hj (le_trans hj.le hk)
    -- Bound tail sum on ball of radius δ < r
    obtain ⟨δ0, hδ0_pos, hδ0_lt⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ ENNReal.ofReal δ0 < r := by
      by_cases htop : r = ⊤
      · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hpos.ne' htop
        exact ⟨r.toReal / 2, by linarith,
          (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr (by linarith)⟩
    have hsum_δ : Summable fun m : ℕ ↦ c m * (δ0 : ℂ) ^ m := by
      have hlt : (‖(δ0 : ℂ)‖₊ : ENNReal) < r := by
        rw [show (‖(δ0 : ℂ)‖₊ : ENNReal) = ENNReal.ofReal ‖(δ0 : ℂ)‖ from (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm,
          Complex.norm_real, Real.norm_of_nonneg hδ0_pos.le]
        exact hδ0_lt
      exact (hs δ0 hlt).summable
    have hbd_tail : ∀ y : ℂ, ‖y‖ ≤ δ0 / 2 →
        ‖g y - c k * y ^ k‖ ≤ ‖y‖ ^ (k + 1) * (2 / δ0 ^ (k + 1)) * ∑' j : ℕ, ‖c (k + 1 + j) * (δ0 : ℂ) ^ (k + 1 + j)‖ := by
      intro y hy
      have hy_lt : (‖y‖₊ : ENNReal) < r := by
        calc (‖y‖₊ : ENNReal) = ENNReal.ofReal ‖y‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg y)).symm
          _ ≤ ENNReal.ofReal δ0 := ENNReal.ofReal_le_ofReal (by linarith)
          _ < r := hδ0_lt
      have hgy := hs y hy_lt
      have hshift : HasSum (fun j : ℕ ↦ c (k + 1 + j) * y ^ (k + 1 + j)) (g y - c k * y ^ k) := by
        rw [← hasSum_nat_add_iff' (k + 1)] at hgy
        have hfin : ∑ i ∈ Finset.range (k + 1), c i * y ^ i = c k * y ^ k := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
            simp [hprev j (Finset.mem_range.mp hj)]), zero_add]
        rw [hfin] at hgy
        refine hgy.congr_fun fun j ↦ ?_; congr 2 <;> omega
      have hdom_sum : Summable fun j : ℕ ↦ ‖c (k + 1 + j) * (δ0 : ℂ) ^ (k + 1 + j)‖ :=
        ((summable_nat_add_iff (k + 1)).mpr hsum_δ.norm).congr fun j ↦ by ring_nf
      have hle_j : ∀ j : ℕ, ‖c (k + 1 + j) * y ^ (k + 1 + j)‖ ≤
          (‖y‖ ^ (k + 1) / δ0 ^ (k + 1)) * ‖c (k + 1 + j) * (δ0 : ℂ) ^ (k + 1 + j)‖ := fun j ↦ by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0_pos.le]
        have hpow_le : ‖y‖ ^ j ≤ δ0 ^ j := pow_le_pow_left₀ (norm_nonneg y) (by linarith) j
        have hδ_pow : 0 < δ0 ^ (k + 1) := pow_pos hδ0_pos (k + 1)
        calc ‖c (k + 1 + j)‖ * ‖y‖ ^ (k + 1 + j)
            = ‖c (k + 1 + j)‖ * (‖y‖ ^ (k + 1) * ‖y‖ ^ j) := by rw [pow_add]
          _ ≤ ‖c (k + 1 + j)‖ * (‖y‖ ^ (k + 1) * δ0 ^ j) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _)
          _ = (‖y‖ ^ (k + 1) / δ0 ^ (k + 1)) * (‖c (k + 1 + j)‖ * (δ0 ^ (k + 1) * δ0 ^ j)) := by
              field_simp [hδ_pow.ne']
          _ = (‖y‖ ^ (k + 1) / δ0 ^ (k + 1)) * (‖c (k + 1 + j)‖ * δ0 ^ (k + 1 + j)) := by rw [← pow_add]
      have h1 : ‖g y - c k * y ^ k‖ ≤ ∑' j : ℕ, ‖c (k + 1 + j) * y ^ (k + 1 + j)‖ := by
        rw [← hshift.tsum_eq]
        exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_j (hdom_sum.mul_left _))
      have h2 := Summable.tsum_le_tsum hle_j
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_j (hdom_sum.mul_left _))
        (hdom_sum.mul_left _)
      rw [tsum_mul_left] at h2
      have h12 := le_trans h1 h2
      have hfac : ‖y‖ ^ (k + 1) / δ0 ^ (k + 1) ≤ ‖y‖ ^ (k + 1) * (2 / δ0 ^ (k + 1)) := by
        have : 0 ≤ ‖y‖ ^ (k + 1) / δ0 ^ (k + 1) := by positivity
        linarith [show ‖y‖ ^ (k + 1) * (2 / δ0 ^ (k + 1)) = 2 * (‖y‖ ^ (k + 1) / δ0 ^ (k + 1)) by ring]
      exact le_trans h12 (mul_le_mul_of_nonneg_right hfac (tsum_nonneg fun _ ↦ norm_nonneg _))
    -- Evaluate at small positive real t → 0: ‖c k‖ ≤ C * t for all small t > 0
    obtain ⟨C0, hC0⟩ := Asymptotics.isBigO_iff.mp hO
    rw [Metric.eventually_nhds_iff] at hC0
    obtain ⟨ε, hε, hε_bd⟩ := hC0
    set M := (2 / δ0 ^ (k + 1)) * ∑' j : ℕ, ‖c (k + 1 + j) * (δ0 : ℂ) ^ (k + 1 + j)‖
    by_contra hck
    have hck_pos : 0 < ‖c k‖ := norm_pos_iff.mpr hck
    set K := max C0 0 + M + 1
    have hK_pos : 0 < K := by positivity
    set t : ℝ := min (min (ε / 2) (δ0 / 2)) (min (1 / 2) (‖c k‖ / (2 * K)))
    have ht_pos : 0 < t := by positivity
    have ht_norm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht_pos]
    have ht_ε : dist (t : ℂ) 0 < ε := by
      rw [dist_zero_right, ht_norm]
      have : t ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have ht_δ : ‖(t : ℂ)‖ ≤ δ0 / 2 := by
      rw [ht_norm]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    have ht_1 : t ≤ 1 := by
      have : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hgt : ‖g (t : ℂ)‖ ≤ max C0 0 * t ^ (k + 1) := by
      have hb := hε_bd ht_ε
      rw [ht_norm, Real.norm_of_nonneg (pow_nonneg ht_pos.le _)] at hb
      have hpow : t ^ (N + 1) ≤ t ^ (k + 1) := pow_le_pow_of_le_one ht_pos.le ht_1 (by omega)
      calc ‖g (t : ℂ)‖ ≤ C0 * t ^ (N + 1) := hb
        _ ≤ max C0 0 * t ^ (N + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C0 0 * t ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    have htail := hbd_tail (t : ℂ) ht_δ
    rw [ht_norm] at htail
    have hck_bd : ‖c k‖ * t ^ k ≤ (max C0 0 + M) * t ^ (k + 1) := by
      have htri : ‖c k * (t : ℂ) ^ k‖ ≤ ‖g (t : ℂ)‖ + ‖g (t : ℂ) - c k * (t : ℂ) ^ k‖ := by
        calc ‖c k * (t : ℂ) ^ k‖ = ‖g (t : ℂ) - (g (t : ℂ) - c k * (t : ℂ) ^ k)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      rw [norm_mul, norm_pow, ht_norm] at htri
      linarith [htail, hgt]
    have hdiv : ‖c k‖ ≤ (max C0 0 + M) * t := by
      have htk : 0 < t ^ k := pow_pos ht_pos k
      have : ‖c k‖ * t ^ k ≤ ((max C0 0 + M) * t) * t ^ k := by
        rw [pow_succ] at hck_bd; linarith
      exact le_of_mul_le_mul_right this htk
    have htK : t ≤ ‖c k‖ / (2 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hfin : (max C0 0 + M) * t < ‖c k‖ := by
      calc (max C0 0 + M) * t < K * t :=
            mul_lt_mul_of_pos_right (by unfold K; linarith) ht_pos
        _ ≤ K * (‖c k‖ / (2 * K)) := mul_le_mul_of_nonneg_left htK hK_pos.le
        _ = ‖c k‖ / 2 := by field_simp [hK_pos.ne']
        _ < ‖c k‖ := by linarith
    linarith

private lemma multipliable_tail_1 {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Multipliable fun i : ℕ ↦ 1 - q ^ (i + m + 1) := by
  apply Complex.multipliable_one_add_of_summable (f := fun i ↦ -q ^ (i + m + 1))
  apply Summable.of_norm
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine (hg.mul_left (‖q‖ ^ (m + 1))).congr fun i ↦ ?_
  rw [norm_neg, norm_pow, ← pow_add]; congr 1; omega

private lemma tprod_one_sub_pow_24_split {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) =
      (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)) ^ 24) *
        ∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24 := by
  have hm : Multipliable fun i : ℕ ↦ 1 - q ^ (i + 1) := ModularForm.multipliable_one_sub_pow hq
  have htail := multipliable_tail_1 hq n
  have h1 : ∀ m : ℕ, (∏' i : ℕ, (1 - q ^ (i + 1))) =
      (∏ i ∈ Finset.range m, (1 - q ^ (i + 1))) * ∏' i : ℕ, (1 - q ^ (i + m + 1)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc]
      congr 1
      have hsucc : Multipliable fun i : ℕ ↦ 1 - q ^ ((i + 1) + m + 1) :=
        (multipliable_tail_1 hq (m + 1)).congr fun i ↦ by congr 2; omega
      have hstep := tprod_eq_zero_mul' (f := fun i : ℕ ↦ 1 - q ^ (i + m + 1)) hsucc
      rw [hstep, zero_add]
      congr 1; exact tprod_congr fun i ↦ by congr 2; omega
  rw [hm.tprod_pow 24, h1 n, mul_pow, ← Finset.prod_pow, ← htail.tprod_pow 24]

private lemma multipliable_tail_24 {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Multipliable fun i : ℕ ↦ (1 - q ^ (i + n + 1)) ^ 24 :=
  (multipliable_tail_1 hq n).pow 24

private lemma discriminant_qExpansion_int (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff n = (z : ℂ) := by
  let P : Polynomial ℤ :=
    Polynomial.X * ∏ i ∈ Finset.range n, (1 - Polynomial.X ^ (i + 1)) ^ 24
  refine ⟨P.coeff n, ?_⟩
  let Pℂ : ℂ → ℂ := fun q ↦ q * ∏ i ∈ Finset.range n, (1 - q ^ (i + 1)) ^ 24
  have hPeq : ∀ q : ℂ, Pℂ q = (P.map (Int.castRingHom ℂ)).eval q := fun q ↦ by
    simp [P, Pℂ, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have hP_sum : ∀ y : ℂ, HasSum (fun m : ℕ ↦ (P.coeff m : ℂ) * y ^ m) (Pℂ y) := fun y ↦ by
    rw [hPeq y, Polynomial.eval_eq_sum_range]
    have hfin : ∀ m, m ∉ Finset.range (P.natDegree + 1) → (P.coeff m : ℂ) * y ^ m = 0 := by
      intro m hm
      have hlt : P.natDegree < m := by rw [Finset.mem_range] at hm; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    rw [show ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.map (Int.castRingHom ℂ)).coeff i * y ^ i =
        ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℂ) * y ^ i by
      refine Finset.sum_congr rfl fun i _ ↦ by simp]
    exact hasSum_sum_of_ne_finset_zero hfin
  have hbigO : (fun q : ℂ ↦ cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ) q - Pℂ q) =O[𝓝 0]
      (fun q : ℂ ↦ ‖q‖ ^ (n + 2)) := by
    let δ : ℝ := min (1 / 2) (1 / (2 * (2 : ℝ) ^ 24))
    have hδ : 0 < δ := by positivity
    refine Asymptotics.isBigO_iff.mpr ⟨4 * (2 : ℝ) ^ 24 * ((2 : ℝ) ^ 24) ^ n, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with q hq
    have hqlt : ‖q‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hqhalf : ‖q‖ ≤ 1 / 2 := le_trans hqlt.le (min_le_left _ _)
    have hqsmall : 2 * (2 : ℝ) ^ 24 * ‖q‖ ≤ 1 := by
      have h1 : ‖q‖ ≤ 1 / (2 * (2 : ℝ) ^ 24) := le_trans hqlt.le (min_le_right _ _)
      have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ 24 := by positivity
      calc 2 * (2 : ℝ) ^ 24 * ‖q‖ ≤ 2 * (2 : ℝ) ^ 24 * (1 / (2 * (2 : ℝ) ^ 24)) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = 1 := by field_simp [hpos.ne']
    have hball : q ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hc := ModularForm.discriminant_cuspFunction_eqOn hball
    rw [show cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ) q = cuspFunction 1 ModularForm.discriminant q from rfl, hc]
    have hsplit := tprod_one_sub_pow_24_split (by linarith : ‖q‖ < 1) n
    have hdiff : q * (∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) - Pℂ q =
        Pℂ q * ((∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1) := by
      simp only [Pℂ]; rw [hsplit]; ring
    rw [hdiff, norm_mul]
    have hP_bd : ‖Pℂ q‖ ≤ ((2 : ℝ) ^ 24) ^ n * ‖q‖ := by
      simp only [Pℂ, norm_mul, norm_prod, norm_pow]
      have hf : ∏ i ∈ Finset.range n, ‖1 - q ^ (i + 1)‖ ^ 24 ≤ ((2 : ℝ) ^ 24) ^ n := by
        calc ∏ i ∈ Finset.range n, ‖1 - q ^ (i + 1)‖ ^ 24
            ≤ ∏ _i ∈ Finset.range n, (2 : ℝ) ^ 24 := by
              refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun i _ ↦ ?_
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 24
              have hqp : ‖q ^ (i + 1)‖ ≤ 1 := by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by linarith)
              calc ‖1 - q ^ (i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (i + 1)‖ := norm_sub_le _ _
                _ ≤ 1 + 1 := by rw [norm_one]; linarith
                _ = 2 := by norm_num
          _ = ((2 : ℝ) ^ 24) ^ n := by simp
      calc ‖q‖ * ∏ i ∈ Finset.range n, ‖1 - q ^ (i + 1)‖ ^ 24
          ≤ ‖q‖ * ((2 : ℝ) ^ 24) ^ n := mul_le_mul_of_nonneg_left hf (norm_nonneg q)
        _ = ((2 : ℝ) ^ 24) ^ n * ‖q‖ := by ring
    have htail_bd : ‖(∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1‖ ≤
        4 * (2 : ℝ) ^ 24 * ‖q‖ ^ (n + 1) := by
      have hmt : Multipliable fun i : ℕ ↦ (1 - q ^ (i + n + 1)) ^ 24 := multipliable_tail_24 (by linarith : ‖q‖ < 1) n
      have hsum_b : Summable fun i : ℕ ↦ (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1) := by
        have hgeom := summable_geometric_of_lt_one (norm_nonneg q) (by linarith : ‖q‖ < 1)
        exact (hgeom.mul_left ((2 : ℝ) ^ 24 * ‖q‖ ^ (n + 1))).congr fun i ↦ by
          rw [show i + n + 1 = (n + 1) + i by omega, pow_add]; ring
      have htsum_b : ∑' i : ℕ, (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1) ≤
          2 * (2 : ℝ) ^ 24 * ‖q‖ ^ (n + 1) := by
        have heq : (fun i : ℕ ↦ (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1)) =
            fun i : ℕ ↦ ((2 : ℝ) ^ 24 * ‖q‖ ^ (n + 1)) * ‖q‖ ^ i := by
          ext i; rw [show i + n + 1 = (n + 1) + i by omega, pow_add]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) (by linarith : ‖q‖ < 1)]
        have hinv : (1 - ‖q‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith [pow_nonneg (norm_nonneg q) (n + 1), show (0 : ℝ) ≤ (2 : ℝ) ^ 24 by positivity]
      have htsum_le1 : ∑' i : ℕ, (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1) ≤ 1 := by
        have hpow_le : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
          rw [pow_succ']
          have : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) (by linarith)
          nlinarith [norm_nonneg q]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 24 by positivity]
      have hfin : ∀ N : ℕ, ‖∏ i ∈ Finset.range N, (1 - q ^ (i + n + 1)) ^ 24 - 1‖ ≤
          4 * (2 : ℝ) ^ 24 * ‖q‖ ^ (n + 1) := fun N ↦ by
        have hf1 := norm_finset_prod_sub_one_le (Finset.range N)
          (fun i ↦ (1 - q ^ (i + n + 1)) ^ 24)
          (fun i ↦ (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1))
          (fun i _ ↦ by
            have hqp : ‖q ^ (i + n + 1)‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by linarith)
            have h := norm_one_sub_pow_sub_one_le 24 hqp
            rw [norm_pow] at h
            nlinarith [pow_nonneg (norm_nonneg q) (i + n + 1)])
          (fun _ _ ↦ by positivity)
        have hsum_le : ∑ i ∈ Finset.range N, (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1) ≤
            ∑' i : ℕ, (2 : ℝ) ^ 24 * ‖q‖ ^ (i + n + 1) :=
          hsum_b.sum_le_tsum _ (fun _ _ ↦ by positivity)
        have hexp := exp_sub_one_le_two_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (le_trans hsum_le htsum_le1)
        linarith
      have htend : Tendsto (fun N : ℕ ↦ ‖∏ i ∈ Finset.range N, (1 - q ^ (i + n + 1)) ^ 24 - 1‖)
          atTop (𝓝 ‖(∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1‖) :=
        ((hmt.hasProd.tendsto_prod_nat).sub_const 1).norm
      exact le_of_tendsto htend (Eventually.of_forall hfin)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) (n + 2))]
    calc ‖Pℂ q‖ * ‖(∏' i : ℕ, (1 - q ^ (i + n + 1)) ^ 24) - 1‖
        ≤ (((2 : ℝ) ^ 24) ^ n * ‖q‖) * (4 * (2 : ℝ) ^ 24 * ‖q‖ ^ (n + 1)) :=
          mul_le_mul hP_bd htail_bd (norm_nonneg _) (by positivity)
      _ = 4 * (2 : ℝ) ^ 24 * ((2 : ℝ) ^ 24) ^ n * ‖q‖ ^ (n + 2) := by
          rw [show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one]; ring
  have hzero := powerSeries_coeff_zero_of_isBigO (r := 1) one_pos
    (g := fun q : ℂ ↦ cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ) q - Pℂ q)
    (c := fun m : ℕ ↦ (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff m - (P.coeff m : ℂ))
    (fun y hy ↦ by
      have h1 := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
        CuspForm.discriminant.holo' (ModularFormClass.bdd_at_infty CuspForm.discriminant) (by exact_mod_cast hy)
      have h2 := hP_sum y
      simpa [smul_eq_mul, sub_mul] using h1.sub h2)
    (N := n + 1) hbigO
  exact sub_eq_zero.mp (hzero n (by omega))

private lemma E4_qExpansion_int : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 ModularForm.E₄).coeff n = (z : ℂ) := fun n ↦ by
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n]
  by_cases h0 : n = 0
  · exact ⟨1, by simp [h0]⟩
  · refine ⟨240 * (σ 3 n : ℤ), ?_⟩
    simp only [h0, ↓reduceIte, show bernoulli 4 = -1 / 30 by decide +kernel]
    push_cast; ring

private lemma E6_qExpansion_int : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 ModularForm.E₆).coeff n = (z : ℂ) := fun n ↦ by
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ n]
  by_cases h0 : n = 0
  · exact ⟨1, by simp [h0]⟩
  · refine ⟨-504 * (σ 5 n : ℤ), ?_⟩
    simp only [h0, ↓reduceIte, show bernoulli 6 = 1 / 42 by decide +kernel]
    push_cast; ring


private lemma intReducesTo_add {p : ℕ} {f₁ f₂ : PowerSeries ℂ} {g₁ g₂ : PowerSeries (ZMod p)}
    (h1 : intReducesTo p f₁ g₁) (h2 : intReducesTo p f₂ g₂) :
    intReducesTo p (f₁ + f₂) (g₁ + g₂) := fun n ↦ by
  obtain ⟨z1, hf1, hg1⟩ := h1 n; obtain ⟨z2, hf2, hg2⟩ := h2 n
  exact ⟨z1 + z2, by rw [map_add, hf1, hf2]; push_cast; rfl, by rw [map_add, hg1, hg2]; push_cast; rfl⟩

private lemma intReducesTo_neg {p : ℕ} {f : PowerSeries ℂ} {g : PowerSeries (ZMod p)}
    (h : intReducesTo p f g) : intReducesTo p (-f) (-g) := fun n ↦ by
  obtain ⟨z, hf, hg⟩ := h n
  exact ⟨-z, by rw [map_neg, hf]; push_cast; rfl, by rw [map_neg, hg]; push_cast; rfl⟩

private lemma intReducesTo_smul {p : ℕ} (a : ℤ) (c : ZMod p) (ha : (a : ZMod p) = c)
    {f : PowerSeries ℂ} {g : PowerSeries (ZMod p)}
    (h : intReducesTo p f g) : intReducesTo p ((a : ℂ) • f) (c • g) := fun n ↦ by
  obtain ⟨z, hf, hg⟩ := h n
  refine ⟨a * z, ?_, ?_⟩
  · simp [hf, smul_eq_mul]
  · simp only [PowerSeries.coeff_smul, hg, smul_eq_mul, Int.cast_mul, ha]

private lemma intReducesTo_mul {p : ℕ} {f₁ f₂ : PowerSeries ℂ} {g₁ g₂ : PowerSeries (ZMod p)}
    (h1 : intReducesTo p f₁ g₁) (h2 : intReducesTo p f₂ g₂) :
    intReducesTo p (f₁ * f₂) (g₁ * g₂) := fun n ↦ by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      ∃ z : ℤ, (∑ x ∈ s, f₁.coeff x.1 * f₂.coeff x.2) = (z : ℂ) ∧
        (∑ x ∈ s, g₁.coeff x.1 * g₂.coeff x.2) = (z : ZMod p) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨z1, hf1, hg1⟩ := h1 x.1; obtain ⟨z2, hf2, hg2⟩ := h2 x.2
      obtain ⟨zs, hfs, hgs⟩ := ih
      exact ⟨z1 * z2 + zs,
        by rw [Finset.sum_insert hx, hf1, hf2, hfs]; push_cast; rfl,
        by rw [Finset.sum_insert hx, hg1, hg2, hgs]; push_cast; rfl⟩
  exact hsum (Finset.HasAntidiagonal.antidiagonal n)

private lemma intReducesTo_pow {p : ℕ} {f : PowerSeries ℂ} {g : PowerSeries (ZMod p)}
    (h : intReducesTo p f g) (m : ℕ) : intReducesTo p (f ^ m) (g ^ m) := by
  induction m with
  | zero =>
    intro n
    by_cases h0 : n = 0
    · exact ⟨1, by simp [h0], by simp [h0]⟩
    · exact ⟨0, by simp [PowerSeries.coeff_one, h0], by simp [PowerSeries.coeff_one, h0]⟩
  | succ m ih =>
    simpa [pow_succ] using intReducesTo_mul ih h

private lemma intReducesTo_unique {p : ℕ} {f : PowerSeries ℂ} {g₁ g₂ : PowerSeries (ZMod p)}
    (h1 : intReducesTo p f g₁) (h2 : intReducesTo p f g₂) : g₁ = g₂ := by
  ext n
  obtain ⟨z1, hf1, hg1⟩ := h1 n; obtain ⟨z2, hf2, hg2⟩ := h2 n
  have hz : z1 = z2 := by exact_mod_cast (hf1.symm.trans hf2)
  rw [hg1, hg2, hz]

private lemma E4_red_one_of_dvd {p : ℕ} (hp : p ∣ 240) : intReducesTo p (qExpansion 1 ModularForm.E₄) 1 := by
  intro n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n]
  by_cases h0 : n = 0
  · exact ⟨1, by simp [h0], by simp [h0]⟩
  · refine ⟨240 * (σ 3 n : ℤ), ?_, ?_⟩
    · simp only [h0, ↓reduceIte, show bernoulli 4 = -1 / 30 by decide +kernel]
      push_cast; ring
    · simp only [PowerSeries.coeff_one, h0, ↓reduceIte]
      have h240 : (240 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff 240 p).mpr hp
      push_cast; rw [h240, zero_mul]

private lemma E6_red_one_of_dvd {p : ℕ} (hp : p ∣ 504) : intReducesTo p (qExpansion 1 ModularForm.E₆) 1 := by
  intro n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ n]
  by_cases h0 : n = 0
  · exact ⟨1, by simp [h0], by simp [h0]⟩
  · refine ⟨-504 * (σ 5 n : ℤ), ?_, ?_⟩
    · simp only [h0, ↓reduceIte, show bernoulli 6 = 1 / 42 by decide +kernel]
      push_cast; ring
    · simp only [PowerSeries.coeff_one, h0, ↓reduceIte]
      have h504 : (504 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff 504 p).mpr hp
      push_cast; rw [h504, neg_zero, zero_mul]

private lemma inModP_add_of_E4_E6_one {p : ℕ}
    (hE4 : intReducesTo p (qExpansion 1 ModularForm.E₄) 1)
    (hE6 : intReducesTo p (qExpansion 1 ModularForm.E₆) 1)
    {g₁ g₂ : PowerSeries (ZMod p)} (h1 : inModP p g₁) (h2 : inModP p g₂) :
    inModP p (g₁ + g₂) := by
  have hzero_of_odd : ∀ {j : ℕ} {g : PowerSeries (ZMod p)} (f : ModularForm 𝒮ℒ (j : ℤ)),
      Odd j → intReducesTo p (qExpansion 1 f) g → g = 0 := fun f ho hf ↦ by
    have hf0 : f = 0 := ModularForm.levelOne_odd_weight_eq_zero (by exact_mod_cast ho) f
    ext n
    obtain ⟨z, hz, hg⟩ := hf n
    rw [hf0, show (⇑(0 : ModularForm 𝒮ℒ _) : ℍ → ℂ) = 0 from rfl, UpperHalfPlane.qExpansion_zero] at hz
    have hz0 : z = 0 := by rw [_root_.map_zero] at hz; exact_mod_cast hz.symm
    simp [hg, hz0]
  have hpad : ∀ {a b : ℕ} (ha : Even a) (hb : Even b) (hab : a ≤ b)
      (fa : ModularForm 𝒮ℒ (a : ℤ)) (fb : ModularForm 𝒮ℒ (b : ℤ))
      {ga gb : PowerSeries (ZMod p)},
      intReducesTo p (qExpansion 1 fa) ga → intReducesTo p (qExpansion 1 fb) gb →
      inModP p (ga + gb) := by
    intro a b ha hb hab fa fb ga gb hfa hfb
    have hdiff_ev : Even (b + 4 - a) := by
      rcases ha with ⟨m, hm⟩; rcases hb with ⟨n, hn⟩; exact ⟨n + 2 - m, by omega⟩
    have hrep : ∃ u v : ℕ, 4 * u + 6 * v = b + 4 - a := by
      rcases hdiff_ev with ⟨t, ht⟩
      by_cases hte : Even t
      · rcases hte with ⟨u, hu⟩; exact ⟨u, 0, by omega⟩
      · rcases Nat.not_even_iff_odd.mp hte with ⟨u, hu⟩
        have : 1 ≤ u := by omega
        exact ⟨u - 1, 1, by omega⟩
    obtain ⟨u, v, huv⟩ := hrep
    have hw1 : (a : ℤ) + (u • (4 : ℤ) + v • (6 : ℤ)) = ((b + 4 : ℕ) : ℤ) := by
      simp only [nsmul_eq_mul]; have : a + (u * 4 + v * 6) = b + 4 := by omega
      exact_mod_cast this
    have hw2 : (b : ℤ) + (4 : ℤ) = ((b + 4 : ℕ) : ℤ) := by push_cast; rfl
    let F1 : ModularForm 𝒮ℒ ((b + 4 : ℕ) : ℤ) :=
      ModularForm.mcast hw1 (fa.mul ((ModularForm.E₄.pow u).mul (ModularForm.E₆.pow v))) rfl
    let F2 : ModularForm 𝒮ℒ ((b + 4 : ℕ) : ℤ) :=
      ModularForm.mcast hw2 (fb.mul ModularForm.E₄) rfl
    refine ⟨b + 4, b + 4, le_rfl, F1 + F2, ?_⟩
    rw [show (⇑(F1 + F2) : ℍ → ℂ) = ⇑F1 + ⇑F2 from rfl, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL F1 F2]
    have hq1 : qExpansion 1 F1 =
        qExpansion 1 fa * ((qExpansion 1 ModularForm.E₄) ^ u * (qExpansion 1 ModularForm.E₆) ^ v) := by
      change qExpansion 1 (fa.mul ((ModularForm.E₄.pow u).mul (ModularForm.E₆.pow v))) = _
      rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    have hq2 : qExpansion 1 F2 = qExpansion 1 fb * qExpansion 1 ModularForm.E₄ := by
      change qExpansion 1 (fb.mul ModularForm.E₄) = _
      exact ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL fb ModularForm.E₄
    rw [hq1, hq2]
    have hr1 : intReducesTo p (qExpansion 1 fa * ((qExpansion 1 ModularForm.E₄) ^ u * (qExpansion 1 ModularForm.E₆) ^ v)) ga := by
      simpa [one_pow, mul_one] using
        intReducesTo_mul hfa (intReducesTo_mul (intReducesTo_pow hE4 u) (intReducesTo_pow hE6 v))
    have hr2 : intReducesTo p (qExpansion 1 fb * qExpansion 1 ModularForm.E₄) gb := by
      simpa [mul_one] using intReducesTo_mul hfb hE4
    exact intReducesTo_add hr1 hr2
  obtain ⟨k₁, j₁, hj₁, f₁, hf₁⟩ := h1
  obtain ⟨k₂, j₂, hj₂, f₂, hf₂⟩ := h2
  by_cases ho1 : Odd j₁
  · rw [hzero_of_odd f₁ ho1 hf₁, zero_add]; exact ⟨k₂, j₂, hj₂, f₂, hf₂⟩
  by_cases ho2 : Odd j₂
  · rw [hzero_of_odd f₂ ho2 hf₂, add_zero]; exact ⟨k₁, j₁, hj₁, f₁, hf₁⟩
  have he1 := Nat.not_odd_iff_even.mp ho1
  have he2 := Nat.not_odd_iff_even.mp ho2
  rcases le_total j₁ j₂ with hle | hle
  · exact hpad he1 he2 hle f₁ f₂ hf₁ hf₂
  · simpa [add_comm] using hpad he2 he1 hle f₂ f₁ hf₂ hf₁

theorem OMA.solution : type_of% @OMA.S_mo_93059.main := by
  have hred_exists : ∀ (p : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k),
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ)) →
      ∃ g : PowerSeries (ZMod p), intReducesTo p (qExpansion 1 f) g := fun p _ f hf ↦ by
    let g : PowerSeries (ZMod p) := PowerSeries.mk fun n ↦ let z : ℤ := Classical.choose (hf n); (z : ZMod p)
    exact ⟨g, fun n ↦ ⟨Classical.choose (hf n), Classical.choose_spec (hf n), by simp [g]⟩⟩
  refine ⟨E4_qExpansion_int, E6_qExpansion_int, discriminant_qExpansion_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p k₁ k₂ g hle ⟨j, hj, f, hf⟩
    exact ⟨j, le_trans hj hle, f, hf⟩
  · intro p
    obtain ⟨E4p, hE4p⟩ := hred_exists p ModularForm.E₄ E4_qExpansion_int
    obtain ⟨E6p, hE6p⟩ := hred_exists p ModularForm.E₆ E6_qExpansion_int
    obtain ⟨Δp, hΔp⟩ := hred_exists p (CuspForm.discriminant : ModularForm 𝒮ℒ 12) discriminant_qExpansion_int
    refine ⟨E4p, E6p, Δp, hE4p, hE6p, hΔp, ⟨4, le_rfl, ModularForm.E₄, hE4p⟩,
      ⟨6, le_rfl, ModularForm.E₆, hE6p⟩, ⟨12, le_rfl, CuspForm.discriminant, hΔp⟩, ?_, ?_⟩
    · have hrel : (1728 : ℂ) • qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
          qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2 := by
        have han_Δ := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
          (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
          CuspForm.discriminant.holo' (ModularFormClass.bdd_at_infty CuspForm.discriminant)
        have han3 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
          (SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E₄.pow 3) one_mem_strictPeriods_SL)
          (ModularForm.E₄.pow 3).holo' (ModularFormClass.bdd_at_infty (ModularForm.E₄.pow 3))
        have han2 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
          (SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E₆.pow 2) one_mem_strictPeriods_SL)
          (ModularForm.E₆.pow 2).holo' (ModularFormClass.bdd_at_infty (ModularForm.E₆.pow 2))
        have hfun : ((1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ)) =
            ((ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ _) : ℍ → ℂ) -
              ((ModularForm.E₆.pow 2 : ModularForm 𝒮ℒ _) : ℍ → ℂ) := by
          ext z
          have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
          change (1728 : ℂ) * ModularForm.discriminant z = (ModularForm.E₄.pow 3) z - (ModularForm.E₆.pow 2) z
          have h3z : (ModularForm.E₄.pow 3) z = ModularForm.E₄ z ^ 3 := by
            change (((1 * ModularForm.E₄ z) * ModularForm.E₄ z) * ModularForm.E₄ z) = _; ring
          have h2z : (ModularForm.E₆.pow 2) z = ModularForm.E₆ z ^ 2 := by
            change (1 * ModularForm.E₆ z) * ModularForm.E₆ z = _; ring
          rw [h3z, h2z]
          linear_combination 1728 * this
        have hq := congr_arg (qExpansion 1) hfun
        rw [UpperHalfPlane.qExpansion_smul han_Δ, UpperHalfPlane.qExpansion_sub han3 han2,
          ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
          ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at hq
        exact hq
      have hL : intReducesTo p ((1728 : ℂ) • qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12))
          ((1728 : PowerSeries (ZMod p)) * Δp) := by
        intro n
        obtain ⟨z, hz, hg⟩ := hΔp n
        refine ⟨1728 * z, ?_, ?_⟩
        · simp only [PowerSeries.coeff_smul, smul_eq_mul]; rw [show (qExpansion 1 (ModularFormClass.modularForm CuspForm.discriminant : ℍ → ℂ)).coeff n = (z : ℂ) from hz]; push_cast; rfl
        · have hc : ((1728 : PowerSeries (ZMod p)) * Δp).coeff n = 1728 * Δp.coeff n := by
            change (PowerSeries.C (1728 : ZMod p) * Δp).coeff n = _
            simp
          rw [hc, hg]; push_cast; rfl
      have hR : intReducesTo p (qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2)
          (E4p ^ 3 - E6p ^ 2) := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact intReducesTo_add (intReducesTo_pow hE4p 3) (intReducesTo_neg (intReducesTo_pow hE6p 2))
      rw [hrel] at hL
      exact intReducesTo_unique hL hR
    · intro hp h0
      have hc1 : Δp.coeff 1 = 0 := by simp [h0]
      obtain ⟨z, hz, hg⟩ := hΔp 1
      have h1 : (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff 1 = 1 :=
        ModularForm.discriminant_qExpansion_coeff_one
      have hz1 : z = 1 := by exact_mod_cast (hz.symm.trans h1)
      subst hz1
      rw [hc1] at hg
      have : Fact p.Prime := ⟨hp⟩
      have h10 : (1 : ZMod p) = 0 := by simpa using hg.symm
      exact one_ne_zero h10
  · intro p
    refine ⟨⟨0, 0, le_rfl, 0, fun n ↦ ⟨0, by simp [UpperHalfPlane.qExpansion_zero], by simp⟩⟩,
      ⟨0, 0, le_rfl, ModularForm.mcast (by simp) (1 : ModularForm 𝒮ℒ 0) rfl, fun n ↦ by
        change ∃ z : ℤ, (qExpansion 1 (1 : ℍ → ℂ)).coeff n = (z : ℂ) ∧ (1 : PowerSeries (ZMod p)).coeff n = (z : ZMod p)
        rw [UpperHalfPlane.qExpansion_one]
        by_cases h0 : n = 0
        · exact ⟨1, by simp [h0], by simp [h0]⟩
        · exact ⟨0, by simp [PowerSeries.coeff_one, h0], by simp [PowerSeries.coeff_one, h0]⟩⟩,
      ?_, ?_, ?_⟩
    · rintro g ⟨k, j, hj, f, hf⟩
      refine ⟨k, j, hj, -f, ?_⟩
      have han := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
        f.holo' (ModularFormClass.bdd_at_infty f)
      rw [show qExpansion 1 ((-f : ModularForm 𝒮ℒ (j : ℤ)) : ℍ → ℂ) = -qExpansion 1 f from
        UpperHalfPlane.qExpansion_neg han]
      exact intReducesTo_neg hf
    · rintro c g ⟨k, j, hj, f, hf⟩
      have ⟨a, ha⟩ : ∃ a : ℤ, (a : ZMod p) = c := by
        cases p with
        | zero => exact ⟨c, rfl⟩
        | succ m => exact ⟨c.val, by simp⟩
      refine ⟨k, j, hj, (a : ℂ) • f, ?_⟩
      have han := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
      rw [show qExpansion 1 (((a : ℂ) • f : ModularForm 𝒮ℒ (j : ℤ)) : ℍ → ℂ) = (a : ℂ) • qExpansion 1 f from
        UpperHalfPlane.qExpansion_smul han (a : ℂ)]
      exact intReducesTo_smul a c ha hf
    · rintro g₁ g₂ ⟨k₁, j₁, hj₁, f₁, hf₁⟩ ⟨k₂, j₂, hj₂, f₂, hf₂⟩
      let fm : ModularForm 𝒮ℒ ((j₁ + j₂ : ℕ) : ℤ) :=
        ModularForm.mcast (by push_cast; rfl) (f₁.mul f₂) rfl
      refine ⟨k₁ + k₂, j₁ + j₂, by omega, fm, ?_⟩
      have hqm : qExpansion 1 fm = qExpansion 1 f₁ * qExpansion 1 f₂ := by
        change qExpansion 1 (f₁.mul f₂) = _
        exact ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL f₁ f₂
      rw [hqm]
      exact intReducesTo_mul hf₁ hf₂
  · intro g₁ g₂ h1 h2
    exact inModP_add_of_E4_E6_one (E4_red_one_of_dvd (by norm_num)) (E6_red_one_of_dvd (by norm_num)) h1 h2
  · intro g₁ g₂ h1 h2
    exact inModP_add_of_E4_E6_one (E4_red_one_of_dvd (by norm_num)) (E6_red_one_of_dvd (by norm_num)) h1 h2
  · exact ⟨1, E4_red_one_of_dvd (by norm_num), rfl⟩
  · exact ⟨1, E6_red_one_of_dvd (by norm_num), rfl⟩
