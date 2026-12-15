import OMAReductions.R_wpc_entropy_influence_conjecture_R7

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R7.H1`
(Walsh–Hadamard Entropic Uncertainty Principle & Exact Block Entropy-Drop Theorem)

We prove `OMA.R_wpc_entropy_influence_conjecture_R7.H1` completely from scratch with zero Gross LSI:

1. **2-Point Walsh–Hadamard Entropic Uncertainty (`two_point_hadamard_uncertainty`)**:
   Using the elementary 1D inequality
   `((1 + t) / 2) ln(1 + t) + ((1 - t) / 2) ln(1 - t) ≤ t² ln 2` for `t ∈ [-1, 1]`
   applied to `u = (a² - b²) / (a² + b²)` and `v = 2ab / (a² + b²)` (`u² + v² = 1`),
   for all `a, b : ℝ`,
   `(a² ln(a²) + b² ln(b²)) / 2 - m ln m ≤ m ln m - ((a+b)/2)² ln(((a+b)/2)²) - ((a-b)/2)² ln(((a-b)/2)²)`
   where `m = (a² + b²) / 2`.
2. **Full `m`-Dimensional Walsh–Hadamard Entropic Uncertainty (`hadamard_uncertainty_cube`)**:
   By induction on `m` combining entropy tensorization, the 2-term log-sum inequality, and
   `two_point_hadamard_uncertainty`, for every `g : (Fin m → Bool) → ℝ`,
   `E[g² ln(g²)] - E[g²] ln(E[g²]) ≤ (∑_S ĝ(S)²) ln(∑_S ĝ(S)²) - ∑_S ĝ(S)² ln(ĝ(S)²)`.
3. **Exact Block Entropy-Drop Theorem (`R7.H1`)**:
   Applying `hadamard_uncertainty_cube n` to each `G_A(y) := fourier (restr f Y y) A` and summing
   over `A : Finset (Fin n)` via `OMA.R_wpc_entropy_influence_conjecture_R7.restr_coeff` yields
   `H(P_Y) - E_y[H(f̂_{Y,y}²)] ≤ H(f̂²) - H(P_Y)`, equivalently
   `H(f̂²) - E_y[H(f̂_{Y,y}²)] ≤ 2 · (H(f̂²) - H(P_Y))`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR7H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 1: 2-Point Walsh–Hadamard Entropic Uncertainty -/

private lemma phi1_le_sq_log2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) ≤ t ^ 2 * Real.log 2 := by
  by_cases ht_eq0 : t = 0
  · subst ht_eq0; simp
  by_cases ht_eq1 : t = 1
  · subst ht_eq1
    have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
    have h2 : (1 - (1 : ℝ)) = 0 := by norm_num
    rw [h1, h2]
    norm_num
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
  let q : ℝ → ℝ := fun x =>
    x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x)) / 2
  let N : ℝ → ℝ := fun x =>
    x * (Real.log (1 + x) - Real.log (1 - x)) / 2 -
      (1 + x) * Real.log (1 + x) - (1 - x) * Real.log (1 - x)
  let F : ℝ → ℝ := fun x =>
    ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x)
  let R : ℝ → ℝ := fun x => F x / x ^ 2
  have hderiv_q : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt q (2 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_1px : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      rwa [zero_add] at h
    have hd_1mx : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rwa [zero_sub] at h
    have hd_den : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
      rwa [show (0 : ℝ) - (2 : ℕ) * x ^ (2 - 1) = -2 * x by norm_num] at h
    have hd1 : HasDerivAt (fun x : ℝ => x / (1 - x ^ 2))
        ((1 * (1 - x ^ 2) - x * (-2 * x)) / (1 - x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div hd_den h1mx2
    have hd2 : HasDerivAt (fun x : ℝ => (Real.log (1 + x) - Real.log (1 - x)) / 2)
        ((1 / (1 + x) - (-1) / (1 - x)) / 2) x :=
      ((hd_1px.log h1px).sub (hd_1mx.log h1mx)).div_const 2
    have heq : (1 * (1 - x ^ 2) - x * (-2 * x)) / (1 - x ^ 2) ^ 2 -
        (1 / (1 + x) - (-1) / (1 - x)) / 2 = 2 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
      field_simp [h1px, h1mx, h1mx2]
      ring
    rw [← heq]
    exact hd1.sub hd2
  have hq_mono : MonotoneOn q (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv_q x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_q x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv_q x (interior_subset hx)).deriv]
      positivity
  have hq_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ q x := by
    intro x hx
    have h0 : q 0 = 0 := by simp [q]
    rw [← h0]
    exact hq_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
  have hderiv_N : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt N (q x) x := by
    intro x hx
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_1px : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      rwa [zero_add] at h
    have hd_1mx : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rwa [zero_sub] at h
    have hd_logdiff : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x))
        (1 / (1 + x) - (-1) / (1 - x)) x :=
      (hd_1px.log h1px).sub (hd_1mx.log h1mx)
    have hd1 : HasDerivAt (fun x : ℝ => x * (Real.log (1 + x) - Real.log (1 - x)) / 2)
        ((1 * (Real.log (1 + x) - Real.log (1 - x)) +
          x * (1 / (1 + x) - (-1) / (1 - x))) / 2) x :=
      ((hasDerivAt_id x).mul hd_logdiff).div_const 2
    have hd2 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      hd_1px.mul (hd_1px.log h1px)
    have hd3 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x :=
      hd_1mx.mul (hd_1mx.log h1mx)
    have heq : (1 * (Real.log (1 + x) - Real.log (1 - x)) +
        x * (1 / (1 + x) - (-1) / (1 - x))) / 2 -
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) -
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) = q x := by
      dsimp only [q]
      field_simp [h1px, h1mx, h1mx2]
      ring
    rw [← heq]
    exact (hd1.sub hd2).sub hd3
  have hN_mono : MonotoneOn N (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv_N x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_N x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv_N x hx').deriv]
      exact hq_nn x hx'
  have hN_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ N x := by
    intro x hx
    have h0 : N 0 = 0 := by simp [N]
    rw [← h0]
    exact hN_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
  have hderiv_R : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt R (N x / x ^ 3) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have h1px : 1 + x ≠ 0 := by linarith
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hd_1px : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      rwa [zero_add] at h
    have hd_1mx : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rwa [zero_sub] at h
    have hd_F1 : HasDerivAt (fun x : ℝ => ((1 + x) / 2) * Real.log (1 + x))
        ((1 / 2) * Real.log (1 + x) + ((1 + x) / 2) * (1 / (1 + x))) x :=
      (hd_1px.div_const 2).mul (hd_1px.log h1px)
    have hd_F2 : HasDerivAt (fun x : ℝ => ((1 - x) / 2) * Real.log (1 - x))
        (((-1) / 2) * Real.log (1 - x) + ((1 - x) / 2) * ((-1) / (1 - x))) x :=
      (hd_1mx.div_const 2).mul (hd_1mx.log h1mx)
    have hd_F : HasDerivAt F ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
      have heq : ((1 / 2) * Real.log (1 + x) + ((1 + x) / 2) * (1 / (1 + x))) +
          (((-1) / 2) * Real.log (1 - x) + ((1 - x) / 2) * ((-1) / (1 - x))) =
          (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
        field_simp [h1px, h1mx]
        ring
      rw [← heq]
      exact hd_F1.add hd_F2
    have hd_sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      have h := hasDerivAt_pow 2 x
      rwa [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x by norm_num] at h
    have hd_div := hd_F.div hd_sq (pow_ne_zero 2 hx_ne)
    have heq : (((Real.log (1 + x) - Real.log (1 - x)) / 2) * x ^ 2 - F x * (2 * x)) /
        (x ^ 2) ^ 2 = N x / x ^ 3 := by
      dsimp only [F, N]
      field_simp [hx_ne]
      ring
    rwa [heq] at hd_div
  have hcont_F : Continuous F := by
    have hF_eq : F = fun x =>
        (1 / 2 : ℝ) * ((1 + x) * Real.log (1 + x)) + (1 / 2 : ℝ) * ((1 - x) * Real.log (1 - x)) := by
      funext x; dsimp only [F]; ring
    rw [hF_eq]
    have h1 : Continuous (fun x : ℝ => (1 + x) * Real.log (1 + x)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  have hR_mono : MonotoneOn R (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · refine hcont_F.continuousOn.div (continuous_pow 2).continuousOn ?_
      intro x hx
      exact pow_ne_zero 2 (ne_of_gt hx.1)
    · rw [interior_Ioc]
      exact fun x hx => (hderiv_R x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hderiv_R x hx).deriv]
      exact div_nonneg (hN_nn x ⟨hx.1.le, hx.2⟩) (pow_nonneg hx.1.le 3)
  have hle : R t ≤ R 1 := hR_mono ⟨ht_pos, ht_lt1.le⟩ ⟨by norm_num, le_refl 1⟩ ht_lt1.le
  have hR1 : R 1 = Real.log 2 := by
    dsimp only [R, F]
    have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
    have h2 : (1 - (1 : ℝ)) = 0 := by norm_num
    rw [h1, h2]
    norm_num
  rw [hR1] at hle
  change F t ≤ t ^ 2 * Real.log 2
  rw [mul_comm]
  exact (div_le_iff₀ (sq_pos_of_pos ht_pos)).mp hle

private lemma phi1_le_sq_log2_symm {t : ℝ} (ht_neg : -1 ≤ t) (ht_pos : t ≤ 1) :
    ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) ≤ t ^ 2 * Real.log 2 := by
  rcases le_total 0 t with h0 | h0
  · exact phi1_le_sq_log2 h0 ht_pos
  · have h := phi1_le_sq_log2 (neg_nonneg.mpr h0) (by linarith)
    have heq1 : 1 + -t = 1 - t := by ring
    have heq2 : 1 - -t = 1 + t := by ring
    have heq3 : (-t) ^ 2 = t ^ 2 := neg_sq t
    rw [heq1, heq2, heq3] at h
    linarith

/-- **2-Point Walsh–Hadamard Entropic Uncertainty Principle**:
for all `a, b : ℝ`,
`(a² ln(a²) + b² ln(b²)) / 2 - m ln m ≤ m ln m - ((a+b)/2)² ln(((a+b)/2)²) - ((a-b)/2)² ln(((a-b)/2)²)`
where `m = (a² + b²) / 2`. -/
lemma two_point_hadamard_uncertainty (a b : ℝ) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤
    ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) -
      ((a + b) / 2) ^ 2 * Real.log (((a + b) / 2) ^ 2) -
      ((a - b) / 2) ^ 2 * Real.log (((a - b) / 2) ^ 2) := by
  by_cases hs : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    subst ha; subst hb; simp
  have hs_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  set m := (a ^ 2 + b ^ 2) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  set u := (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)
  set v := (2 * a * b) / (a ^ 2 + b ^ 2)
  have hu_neg : -1 ≤ u := by
    dsimp [u]; rw [le_div_iff₀ hs_pos]; nlinarith [sq_nonneg a, sq_nonneg b]
  have hu_pos : u ≤ 1 := by
    dsimp [u]; rw [div_le_iff₀ hs_pos]; nlinarith [sq_nonneg a, sq_nonneg b]
  have hv_neg : -1 ≤ v := by
    dsimp [v]; rw [le_div_iff₀ hs_pos]; nlinarith [sq_nonneg (a + b)]
  have hv_pos : v ≤ 1 := by
    dsimp [v]; rw [div_le_iff₀ hs_pos]; nlinarith [sq_nonneg (a - b)]
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]; field_simp [ne_of_gt hs_pos]; ring
  have hmul_log : ∀ c x : ℝ, 0 < c → 0 ≤ x →
      (c * x) * Real.log (c * x) = c * x * Real.log c + c * (x * Real.log x) := by
    intro c x hc hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Real.log_mul (ne_of_gt hc) hx0]; ring
  have ha2 : a ^ 2 = m * (1 + u) := by dsimp [m, u]; field_simp [ne_of_gt hs_pos]; ring
  have hb2 : b ^ 2 = m * (1 - u) := by dsimp [m, u]; field_simp [ne_of_gt hs_pos]; ring
  have hp2 : ((a + b) / 2) ^ 2 = (m / 2) * (1 + v) := by
    dsimp [m, v]; field_simp [ne_of_gt hs_pos]; ring
  have hm2 : ((a - b) / 2) ^ 2 = (m / 2) * (1 - v) := by
    dsimp [m, v]; field_simp [ne_of_gt hs_pos]; ring
  have hla : a ^ 2 * Real.log (a ^ 2) =
      m * (1 + u) * Real.log m + m * ((1 + u) * Real.log (1 + u)) := by
    rw [ha2]; exact hmul_log m (1 + u) hm_pos (by linarith)
  have hlb : b ^ 2 * Real.log (b ^ 2) =
      m * (1 - u) * Real.log m + m * ((1 - u) * Real.log (1 - u)) := by
    rw [hb2]; exact hmul_log m (1 - u) hm_pos (by linarith)
  have hlp : ((a + b) / 2) ^ 2 * Real.log (((a + b) / 2) ^ 2) =
      (m / 2) * (1 + v) * (Real.log m - Real.log 2) + (m / 2) * ((1 + v) * Real.log (1 + v)) := by
    rw [hp2, hmul_log (m / 2) (1 + v) (by linarith) (by linarith),
      Real.log_div (ne_of_gt hm_pos) (by norm_num)]
  have hlm : ((a - b) / 2) ^ 2 * Real.log (((a - b) / 2) ^ 2) =
      (m / 2) * (1 - v) * (Real.log m - Real.log 2) + (m / 2) * ((1 - v) * Real.log (1 - v)) := by
    rw [hm2, hmul_log (m / 2) (1 - v) (by linarith) (by linarith),
      Real.log_div (ne_of_gt hm_pos) (by norm_num)]
  have hphi_u := phi1_le_sq_log2_symm hu_neg hu_pos
  have hphi_v := phi1_le_sq_log2_symm hv_neg hv_pos
  have hphi_sum :
      (((1 + u) / 2) * Real.log (1 + u) + ((1 - u) / 2) * Real.log (1 - u)) +
      (((1 + v) / 2) * Real.log (1 + v) + ((1 - v) / 2) * Real.log (1 - v)) ≤ Real.log 2 := by
    have hlog_eq : u ^ 2 * Real.log 2 + v ^ 2 * Real.log 2 = Real.log 2 := by
      rw [← add_mul, huv, one_mul]
    linarith
  have hmul_sum : m * ((((1 + u) / 2) * Real.log (1 + u) + ((1 - u) / 2) * Real.log (1 - u)) +
      (((1 + v) / 2) * Real.log (1 + v) + ((1 - v) / 2) * Real.log (1 - v))) ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_left hphi_sum hm_pos.le
  change (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 - m * Real.log m ≤
    m * Real.log m - ((a + b) / 2) ^ 2 * Real.log (((a + b) / 2) ^ 2) -
      ((a - b) / 2) ^ 2 * Real.log (((a - b) / 2) ^ 2)
  rw [hla, hlb, hlp, hlm]
  linarith

/-! ### Part 2: Full `m`-Dimensional Walsh–Hadamard Entropic Uncertainty on `{±1}ᵐ` -/

private lemma kl_half_subadd {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, u i) * Real.log (∑ i ∈ s, u i) + (∑ i ∈ s, v i) * Real.log (∑ i ∈ s, v i) -
      ((∑ i ∈ s, u i) + (∑ i ∈ s, v i)) * Real.log ((∑ i ∈ s, u i) + (∑ i ∈ s, v i)) ≤
    ∑ i ∈ s, (u i * Real.log (u i) + v i * Real.log (v i) - (u i + v i) * Real.log (u i + v i)) := by
  set U := ∑ i ∈ s, u i
  set V := ∑ i ∈ s, v i
  have hU : 0 ≤ U := Finset.sum_nonneg hu
  have hV : 0 ≤ V := Finset.sum_nonneg hv
  by_cases hUV : U + V = 0
  · have hU0 : U = 0 := by linarith
    have hV0 : V = 0 := by linarith
    have hu0 : ∀ i ∈ s, u i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0
    have hv0 : ∀ i ∈ s, v i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hv).mp hV0
    have hrhs : ∑ i ∈ s, (u i * Real.log (u i) + v i * Real.log (v i) -
        (u i + v i) * Real.log (u i + v i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hu0 i hi, hv0 i hi]; simp
    rw [hU0, hV0, hrhs]; simp
  have hUV_pos : 0 < U + V := lt_of_le_of_ne (by linarith) (Ne.symm hUV)
  have hpiece : ∀ x y X Y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ X → 0 ≤ Y → 0 < X + Y →
      x * Real.log X - x * Real.log (X + Y) - (x * Real.log x - x * Real.log (x + y)) ≤
        (x + y) * X / (X + Y) - x := by
    intro x y X Y hx hy hxX hY hXY
    by_cases hx0 : x = 0
    · subst hx0
      have hX0 : 0 ≤ X := hxX
      simp only [zero_mul, sub_zero, zero_add]
      positivity
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hxy_pos : 0 < x + y := by linarith
      have hX_pos : 0 < X := lt_of_lt_of_le hx_pos hxX
      have hlog_eq : x * Real.log X - x * Real.log (X + Y) -
          (x * Real.log x - x * Real.log (x + y)) =
          x * Real.log ((X * (x + y)) / (x * (X + Y))) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (ne_of_gt hX_pos) (ne_of_gt hxy_pos),
          Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hXY)]
        ring
      rw [hlog_eq]
      have hle := Real.log_le_sub_one_of_pos (show 0 < (X * (x + y)) / (x * (X + Y)) by positivity)
      have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
      have hcancel : x * ((X * (x + y)) / (x * (X + Y)) - 1) = (x + y) * X / (X + Y) - x := by
        field_simp [ne_of_gt hx_pos, ne_of_gt hXY]
      linarith
  have hterm : ∀ i ∈ s,
      u i * Real.log U + v i * Real.log V - (u i + v i) * Real.log (U + V) ≤
      u i * Real.log (u i) + v i * Real.log (v i) - (u i + v i) * Real.log (u i + v i) := by
    intro i hi
    have hui : 0 ≤ u i := hu i hi
    have hvi : 0 ≤ v i := hv i hi
    have huU : u i ≤ U := Finset.single_le_sum hu hi
    have hvV : v i ≤ V := Finset.single_le_sum hv hi
    have h1 := hpiece (u i) (v i) U V hui hvi huU hV hUV_pos
    have h2 := hpiece (v i) (u i) V U hvi hui hvV hU (by linarith)
    have hsum0 : ((u i + v i) * U / (U + V) - u i) + ((u i + v i) * V / (U + V) - v i) = 0 := by
      field_simp [ne_of_gt hUV_pos]
      ring
    have hadd_uv : v i + u i = u i + v i := add_comm (v i) (u i)
    have hadd_UV : V + U = U + V := add_comm V U
    rw [hadd_uv, hadd_UV] at h2
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, (u i * Real.log U + v i * Real.log V - (u i + v i) * Real.log (U + V)) =
      U * Real.log U + V * Real.log V - (U + V) * Real.log (U + V) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
    rfl
  rwa [hlhs] at hsum

private lemma log_sum_two {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ((∑ i ∈ s, u i) * Real.log (∑ i ∈ s, u i) + (∑ i ∈ s, v i) * Real.log (∑ i ∈ s, v i)) / 2 -
      (((∑ i ∈ s, u i) + (∑ i ∈ s, v i)) / 2) * Real.log (((∑ i ∈ s, u i) + (∑ i ∈ s, v i)) / 2) ≤
    ∑ i ∈ s, ((u i * Real.log (u i) + v i * Real.log (v i)) / 2 -
      ((u i + v i) / 2) * Real.log ((u i + v i) / 2)) := by
  have hhalf : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x * Real.log x + y * Real.log y) / 2 - ((x + y) / 2) * Real.log ((x + y) / 2) =
        (x * Real.log x + y * Real.log y - (x + y) * Real.log (x + y)) / 2 +
          ((x + y) / 2) * Real.log 2 := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · rw [hxy]; simp
    · rw [Real.log_div hxy (by norm_num)]; ring
  rw [hhalf _ _ (Finset.sum_nonneg hu) (Finset.sum_nonneg hv)]
  have hrhs : ∑ i ∈ s, ((u i * Real.log (u i) + v i * Real.log (v i)) / 2 -
        ((u i + v i) / 2) * Real.log ((u i + v i) / 2)) =
      (∑ i ∈ s, (u i * Real.log (u i) + v i * Real.log (v i) -
        (u i + v i) * Real.log (u i + v i))) / 2 +
      (((∑ i ∈ s, u i) + (∑ i ∈ s, v i)) / 2) * Real.log 2 := by
    have h1 : ∀ i ∈ s, (u i * Real.log (u i) + v i * Real.log (v i)) / 2 -
        ((u i + v i) / 2) * Real.log ((u i + v i) / 2) =
        (u i * Real.log (u i) + v i * Real.log (v i) - (u i + v i) * Real.log (u i + v i)) / 2 +
          ((u i + v i) / 2) * Real.log 2 := fun i hi => hhalf (u i) (v i) (hu i hi) (hv i hi)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hrhs]
  have hkl := kl_half_subadd s u v hu hv
  linarith

private noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

private def chi {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ T, sgn (x i)

private noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi T x)

private noncomputable def entSq {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  avg (fun x => g x ^ 2 * Real.log (g x ^ 2)) -
    avg (fun x => g x ^ 2) * Real.log (avg (fun x => g x ^ 2))

private noncomputable def phiHat {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ S : Finset (Fin m), fhat g S ^ 2) * Real.log (∑ S : Finset (Fin m), fhat g S ^ 2) -
    ∑ S : Finset (Fin m), fhat g S ^ 2 * Real.log (fhat g S ^ 2)

private lemma sum_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
      ∑ y : Fin m → Bool, (F (Fin.insertNth 0 false y) + F (Fin.insertNth 0 true y)) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Bool) 0 p.1 p.2
      invFun := fun x => (x 0, fun j => x (Fin.succAbove 0 j))
      left_inv := fun ⟨b, y⟩ => by
        dsimp only
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => Bool) 0 b y) ?_
        ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) 0 b y j
      right_inv := fun x => by
        dsimp only; ext j
        refine Fin.succAboveCases 0 ?_ ?_ j
        · exact Fin.insertNth_apply_same (α := fun _ => Bool) 0 (x 0) _
        · intro k; exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) 0 (x 0) _ k }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (Fin.insertNth 0 true y) + F (Fin.insertNth 0 false y) = _
  ring

private lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
             avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth0, Finset.sum_add_distrib, pow_succ]
  ring

private lemma not_mem_map_succAbove0 {m : ℕ} (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ T.map (Fin.succAboveEmb 0) := by
  simp

private lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => by simp [Fin.succAboveEmb]

private lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi
  rw [Finset.prod_insert (not_mem_map_succAbove0 T), Fin.insertNth_apply_same]
  exact congrArg (sgn b * ·) (chi_map0 T b y)

private lemma sum_finset_split0 {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ T : Finset (Fin m),
        (F (T.map (Fin.succAboveEmb 0)) + F (insert 0 (T.map (Fin.succAboveEmb 0)))) := by
  let e : Bool × Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.1 then insert 0 (p.2.map (Fin.succAboveEmb 0)) else p.2.map (Fin.succAboveEmb 0)
      invFun := fun S => (0 ∈ S, Finset.univ.filter (fun j : Fin m => Fin.succAbove 0 j ∈ S))
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · ext
          · simp
          · simp [Fin.succAboveEmb]
        · ext
          · simp
          · simp [Fin.succAboveEmb]
      right_inv := fun S => by
        dsimp only
        split_ifs with h0
        · ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.succAboveEmb_apply]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact of_decide_eq_true h0
            · exact hj
          · intro hx
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx0
              exact Or.inr ⟨j, hx, rfl⟩
        · ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hx0 : x ≠ 0 := fun h => h0 (decide_eq_true (h ▸ hx))
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx0
            exact ⟨j, hx, rfl⟩ }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by simp [e, add_comm]

private lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      (fhat (fun y => g (Fin.insertNth 0 false y)) T +
       fhat (fun y => g (Fin.insertNth 0 true y)) T) / 2 := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_map0]

private lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      (fhat (fun y => g (Fin.insertNth 0 false y)) T -
       fhat (fun y => g (Fin.insertNth 0 true y)) T) / 2 := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_insert_map0]
  have hs0 : sgn false = 1 := rfl
  have hs1 : sgn true = -1 := rfl
  simp_rw [hs0, hs1, one_mul, neg_one_mul]
  have hneg : avg (fun y => -(g (Fin.insertNth 0 true y) * chi T y)) =
      -avg (fun y => g (Fin.insertNth 0 true y) * chi T y) := by
    unfold avg; rw [Finset.sum_neg_distrib, neg_div]
  have hrew : (fun y => g (Fin.insertNth 0 true y) * -chi T y) =
      (fun y => -(g (Fin.insertNth 0 true y) * chi T y)) := by funext y; ring
  rw [hrew, hneg]; ring

private lemma parseval_real : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    ∑ S : Finset (Fin m), fhat g S ^ 2 = avg (fun x => g x ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [huniv, Finset.sum_singleton]
    unfold fhat avg chi
    rw [hfun]; simp
  | succ m ih =>
    intro g
    rw [sum_finset_split0]
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 true y)
    have hstep : ∀ T : Finset (Fin m),
        fhat g (T.map (Fin.succAboveEmb 0)) ^ 2 +
          fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) ^ 2 =
        (fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2 := by
      intro T; rw [fhat_map0, fhat_insert_map0]; dsimp [g0, g1]; ring
    simp_rw [hstep]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ih g0, ih g1, avg_insertNth0]

/-- **Full `m`-Dimensional Walsh–Hadamard Entropic Uncertainty Principle on `{±1}ᵐ`**:
for every `m : ℕ` and every `g : (Fin m → Bool) → ℝ`,
`E[g² ln(g²)] - E[g²] ln(E[g²]) ≤ (∑_S ĝ(S)²) ln(∑_S ĝ(S)²) - ∑_S ĝ(S)² ln(ĝ(S)²)`. -/
theorem hadamard_uncertainty_cube : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    entSq g ≤ phiHat g := by
  intro m
  induction m with
  | zero =>
    intro g
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    unfold entSq phiHat avg
    rw [hfun, huniv]; simp
  | succ m ih =>
    intro g
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 true y)
    set P0 := avg (fun y => g0 y ^ 2)
    set P1 := avg (fun y => g1 y ^ 2)
    have hP0 : ∑ T : Finset (Fin m), fhat g0 T ^ 2 = P0 := parseval_real m g0
    have hP1 : ∑ T : Finset (Fin m), fhat g1 T ^ 2 = P1 := parseval_real m g1
    have hP : ∑ S : Finset (Fin (m + 1)), fhat g S ^ 2 = (P0 + P1) / 2 := by
      rw [parseval_real, avg_insertNth0]
    have hent_split : entSq g =
        (entSq g0 + entSq g1) / 2 +
        ((P0 * Real.log P0 + P1 * Real.log P1) / 2 -
          ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2)) := by
      unfold entSq
      rw [avg_insertNth0 (fun x => g x ^ 2 * Real.log (g x ^ 2)),
        avg_insertNth0 (fun x => g x ^ 2)]
      change (avg (fun y => g0 y ^ 2 * Real.log (g0 y ^ 2)) +
              avg (fun y => g1 y ^ 2 * Real.log (g1 y ^ 2))) / 2 -
          ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) = _
      ring
    have hphi_split : phiHat g =
        ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) -
        ∑ T : Finset (Fin m),
          (((fhat g0 T + fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T + fhat g1 T) / 2) ^ 2) +
           ((fhat g0 T - fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T - fhat g1 T) / 2) ^ 2)) := by
      unfold phiHat
      rw [hP, sum_finset_split0]
      congr 1
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [fhat_map0, fhat_insert_map0]
    have hphi0 : phiHat g0 =
        P0 * Real.log P0 - ∑ T : Finset (Fin m), fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) := by
      unfold phiHat; rw [hP0]
    have hphi1 : phiHat g1 =
        P1 * Real.log P1 - ∑ T : Finset (Fin m), fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2) := by
      unfold phiHat; rw [hP1]
    have ih0 := ih g0
    have ih1 := ih g1
    rw [hphi0] at ih0
    rw [hphi1] at ih1
    have hlogsum : (P0 * Real.log P0 + P1 * Real.log P1) / 2 -
        ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) ≤
        ∑ T : Finset (Fin m),
          ((fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) + fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 -
           ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2)) := by
      have h := log_sum_two (Finset.univ : Finset (Finset (Fin m)))
        (fun T => fhat g0 T ^ 2) (fun T => fhat g1 T ^ 2)
        (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      rwa [hP0, hP1] at h
    have h2pt_sum :
        ∑ T : Finset (Fin m),
          ((fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) + fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 -
           ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2)) ≤
        ∑ T : Finset (Fin m),
          (((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) -
           ((fhat g0 T + fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T + fhat g1 T) / 2) ^ 2) -
           ((fhat g0 T - fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T - fhat g1 T) / 2) ^ 2)) :=
      Finset.sum_le_sum fun T _ => two_point_hadamard_uncertainty (fhat g0 T) (fhat g1 T)
    have hsum_alg :
        2 * ∑ T : Finset (Fin m),
          ((fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) + fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 -
           ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2)) -
        (∑ T : Finset (Fin m), fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) +
         ∑ T : Finset (Fin m), fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 ≤
        -(∑ T : Finset (Fin m),
          (((fhat g0 T + fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T + fhat g1 T) / 2) ^ 2) +
           ((fhat g0 T - fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T - fhat g1 T) / 2) ^ 2))) := by
      have hcomb :
          2 * ∑ T : Finset (Fin m),
            ((fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) + fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 -
             ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2)) -
          (∑ T : Finset (Fin m), fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) +
           ∑ T : Finset (Fin m), fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 +
          ∑ T : Finset (Fin m),
            (((fhat g0 T + fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T + fhat g1 T) / 2) ^ 2) +
             ((fhat g0 T - fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T - fhat g1 T) / 2) ^ 2)) =
          ∑ T : Finset (Fin m),
            (((fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) + fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 -
              ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2)) -
             (((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) -
              ((fhat g0 T + fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T + fhat g1 T) / 2) ^ 2) -
              ((fhat g0 T - fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T - fhat g1 T) / 2) ^ 2))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      have hle0 : ∑ T : Finset (Fin m),
          (((fhat g0 T ^ 2 * Real.log (fhat g0 T ^ 2) + fhat g1 T ^ 2 * Real.log (fhat g1 T ^ 2)) / 2 -
            ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2)) -
           (((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) * Real.log ((fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2) -
            ((fhat g0 T + fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T + fhat g1 T) / 2) ^ 2) -
            ((fhat g0 T - fhat g1 T) / 2) ^ 2 * Real.log (((fhat g0 T - fhat g1 T) / 2) ^ 2))) ≤ 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      linarith
    rw [hent_split, hphi_split]
    linarith

/-! ### Part 3: Block-Restriction Fourier Identity and Proof of `R7.H1` -/

/-- Main theorem proving `OMA.R_wpc_entropy_influence_conjecture_R7.H1` with exact constant `2`. -/
theorem r7_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R7.H1 := by
  intro n f Y
  let G : Finset (Fin n) → (Fin n → Bool) → ℝ := fun A y =>
    fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) A
  let P : Finset (Fin n) → ℝ := fun A =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ Y = A), fourier f S ^ 2
  have hfhat_G : ∀ A B : Finset (Fin n), fhat (G A) B =
      if B ⊆ Y ∧ A ∩ Y = ∅ then fourier f (A ∪ B) else 0 := by
    intro A B
    unfold fhat avg chi
    dsimp only [G]
    simp_rw [OMA.R_wpc_entropy_influence_conjecture_R7.fourier_eq_div]
    exact OMA.R_wpc_entropy_influence_conjecture_R7.restr_coeff (fun z => sgn (f z)) Y A B
  have havg_GA : ∀ A : Finset (Fin n), avg (fun y => G A y ^ 2) = P A := by
    intro A
    unfold avg
    dsimp only [G, P]
    have h := OMA.R_wpc_entropy_influence_conjecture_R7.avg_restr_weighted f Y
      (fun B => if B = A then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [h, Finset.sum_filter]
  have hsum_unc :
      ∑ A : Finset (Fin n), entSq (G A) ≤ ∑ A : Finset (Fin n), phiHat (G A) :=
    Finset.sum_le_sum fun A _ => hadamard_uncertainty_cube n (G A)
  have hlog_inv : ∀ u : ℝ, u * Real.log (1 / u) = -(u * Real.log u) := by
    intro u; rw [one_div, Real.log_inv]; ring
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hP_log : ∑ A : Finset (Fin n), P A * Real.log (1 / P A) =
      Real.log 2 * ∑ A : Finset (Fin n), P A * Real.logb 2 (1 / P A) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Real.logb]
    field_simp [hlog2]
  have hLHS : ∑ A : Finset (Fin n), entSq (G A) =
      Real.log 2 *
        ((∑ A : Finset (Fin n), P A * Real.logb 2 (1 / P A)) -
         (∑ y : Fin n → Bool,
           spectralEntropy (fun x => f (fun i => if i ∈ Y then y i else x i))) / (2 : ℝ) ^ n) := by
    have hterm : ∀ A : Finset (Fin n), entSq (G A) =
        P A * Real.log (1 / P A) - avg (fun y => G A y ^ 2 * Real.log (1 / G A y ^ 2)) := by
      intro A
      unfold entSq
      rw [havg_GA A]
      have h1 : avg (fun y => G A y ^ 2 * Real.log (1 / G A y ^ 2)) =
          -avg (fun y => G A y ^ 2 * Real.log (G A y ^ 2)) := by
        unfold avg
        simp_rw [hlog_inv]
        rw [Finset.sum_neg_distrib, neg_div]
      rw [h1, hlog_inv]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hswap : ∑ A : Finset (Fin n), avg (fun y => G A y ^ 2 * Real.log (1 / G A y ^ 2)) =
        Real.log 2 * ((∑ y : Fin n → Bool,
          spectralEntropy (fun x => f (fun i => if i ∈ Y then y i else x i))) / (2 : ℝ) ^ n) := by
      unfold avg spectralEntropy
      rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp [G]
      rw [Real.logb]
      field_simp [hlog2]
    rw [hP_log, hswap]; ring
  have hRHS : ∑ A : Finset (Fin n), phiHat (G A) =
      Real.log 2 *
        (spectralEntropy f - ∑ A : Finset (Fin n), P A * Real.logb 2 (1 / P A)) := by
    have hterm : ∀ A : Finset (Fin n), phiHat (G A) =
        -(P A * Real.log (1 / P A)) +
        ∑ B : Finset (Fin n), fhat (G A) B ^ 2 * Real.log (1 / fhat (G A) B ^ 2) := by
      intro A
      unfold phiHat
      rw [parseval_real, havg_GA A]
      have hsum_neg : ∑ B : Finset (Fin n), fhat (G A) B ^ 2 * Real.log (1 / fhat (G A) B ^ 2) =
          -(∑ B : Finset (Fin n), fhat (G A) B ^ 2 * Real.log (fhat (G A) B ^ 2)) := by
        simp_rw [hlog_inv]
        rw [Finset.sum_neg_distrib]
      rw [hsum_neg, hlog_inv]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hspec : ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        fhat (G A) B ^ 2 * Real.log (1 / fhat (G A) B ^ 2) =
        Real.log 2 * spectralEntropy f := by
      have hsplit : ∀ A B : Finset (Fin n),
          fhat (G A) B ^ 2 * Real.log (1 / fhat (G A) B ^ 2) =
          if B ⊆ Y ∧ A ∩ Y = ∅ then
            fourier f (A ∪ B) ^ 2 * Real.log (1 / fourier f (A ∪ B) ^ 2)
          else 0 := by
        intro A B
        rw [hfhat_G]
        split_ifs <;> simp
      simp_rw [hsplit]
      rw [OMA.R_wpc_entropy_influence_conjecture_R7.sum_split_sdiff_inter]
      simp_rw [Finset.sdiff_union_inter]
      unfold spectralEntropy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Real.logb]
      field_simp [hlog2]
    rw [hP_log, hspec]; ring
  rw [hLHS, hRHS] at hsum_unc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hsum_unc hlog2_pos.le
  rw [mul_div_cancel_left₀ _ (ne_of_gt hlog2_pos),
    mul_div_cancel_left₀ _ (ne_of_gt hlog2_pos)] at hdiv
  dsimp only [P] at hdiv
  linarith

end OMA.FEIR7H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R7.H1 :=
  OMA.FEIR7H1.r7_h1_proof
