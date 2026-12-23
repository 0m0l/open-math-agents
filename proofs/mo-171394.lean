import OMAStatements.S_mo_171394
-- Credit: @dynamicwebpaige

open scoped BigOperators Topology
open Finset Filter Set Complex

namespace MO171394

/-- `n`-th forward difference at `0`: `∑_{k=0}^n C(n,k) (-1)^{n-k} a_k`. -/
def dSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k

/-- `n`-th forward difference at `1`: `∑_{k=0}^n C(n,k) (-1)^{n-k} a_{k+1}`. -/
def eSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)

lemma dSeq_zero (a : ℕ → ℝ) : dSeq a 0 = a 0 := by
  simp [dSeq]

lemma S1_eq_sub (a : ℕ → ℝ) (n : ℕ) :
    OMA.S_mo_171394.S1 a n = eSeq a n - dSeq a n := by
  unfold OMA.S_mo_171394.S1 eSeq dSeq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma S2_eq_add (a : ℕ → ℝ) (n : ℕ) :
    OMA.S_mo_171394.S2 a n = eSeq a n + dSeq a n := by
  unfold OMA.S_mo_171394.S2 eSeq dSeq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma S1_mul_S2_eq (a : ℕ → ℝ) (n : ℕ) :
    OMA.S_mo_171394.S1 a n * OMA.S_mo_171394.S2 a n =
      (eSeq a n) ^ 2 - (dSeq a n) ^ 2 := by
  rw [S1_eq_sub, S2_eq_add]
  ring

/-- Pascal recurrence relating `eSeq` and `dSeq`: `e_n = d_n + d_{n+1}`. -/
lemma eSeq_eq_dSeq_add (a : ℕ → ℝ) (n : ℕ) :
    eSeq a n = dSeq a n + dSeq a (n + 1) := by
  unfold eSeq dSeq
  rw [Finset.sum_range_succ (fun k => ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ (n + 1 - k) * a k)]
  rw [Finset.sum_range_succ' (fun k => ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ (n + 1 - k) * a k)]
  rw [Finset.sum_range_succ' (fun k => (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k)]
  rw [Finset.sum_range_succ (fun k => (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1))]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
    Nat.cast_one, one_mul, pow_succ]
  have hsum :
      ∑ k ∈ Finset.range n, (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1) =
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (n - (k + 1)) * a (k + 1) +
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (n + 1 - (k + 1)) * a (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hsub2 : n + 1 - (k + 1) = n - k := by omega
    rw [hsub2, Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ]
    ring
  linarith

/-- Unimodality and strict log-concavity imply exponential decay `a k ≤ C * ρ ^ k` with `ρ < 1`. -/
lemma exists_exp_decay {a : ℕ → ℝ} (hpos : ∀ k, 0 < a k)
    (huni : OMA.S_mo_171394.Unimodal a) (hlc : OMA.S_mo_171394.LogConcave a) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k, a k ≤ C * ρ ^ k := by
  rcases huni with ⟨m, hinc, hdec⟩
  let ρ : ℝ := a (m + 1) / a m
  have hρ_pos : 0 < ρ := div_pos (hpos (m + 1)) (hpos m)
  have hρ_lt : ρ < 1 := (div_lt_one (hpos m)).mpr (hdec m le_rfl)
  have hratio_anti : ∀ k, a (k + 2) / a (k + 1) ≤ a (k + 1) / a k := fun k => by
    have h1 := hlc (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    rw [div_le_div_iff₀ (hpos (k + 1)) (hpos k)]
    nlinarith [h1]
  have hratio_le : ∀ j, a (m + j + 1) / a (m + j) ≤ ρ := by
    intro j
    induction j with
    | zero => simp [ρ]
    | succ j ih =>
      have hstep := hratio_anti (m + j)
      have hrew1 : m + (j + 1) + 1 = m + j + 2 := by omega
      have hrew2 : m + (j + 1) = m + j + 1 := by omega
      rw [hrew1, hrew2]
      exact le_trans hstep ih
  have htail : ∀ j, a (m + j) ≤ a m * ρ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : a (m + j + 1) ≤ a (m + j) * ρ := by
        have := hratio_le j
        rwa [div_le_iff₀ (hpos (m + j)), mul_comm] at this
      have hrew : m + (j + 1) = m + j + 1 := by omega
      rw [hrew, pow_succ]
      nlinarith [hρ_pos]
  have hhead : ∀ k ≤ m, a k ≤ a m := by
    intro k hk
    have : ∀ d, ∀ j, j + d = m → a j ≤ a m := by
      intro d
      induction d with
      | zero => intro j hj; simp at hj; rw [hj]
      | succ d ih =>
        intro j hj
        have hlt : j < m := by omega
        exact le_trans (le_of_lt (hinc j hlt)) (ih (j + 1) (by omega))
    exact this (m - k) k (by omega)
  refine ⟨a m * ρ⁻¹ ^ m, ρ, mul_pos (hpos m) (pow_pos (inv_pos.mpr hρ_pos) m), hρ_pos, hρ_lt, ?_⟩
  intro k
  by_cases hkm : m ≤ k
  · have hk := htail (k - m)
    rw [Nat.add_sub_of_le hkm] at hk
    calc a k ≤ a m * ρ ^ (k - m) := hk
      _ = a m * ρ⁻¹ ^ m * ρ ^ k := by
        rw [mul_assoc]
        congr 1
        have hpow : ρ ^ k = ρ ^ m * ρ ^ (k - m) := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        rw [hpow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hρ_pos), one_pow, one_mul]
  · push Not at hkm
    have h1 : a k ≤ a m := hhead k (le_of_lt hkm)
    have h2 : (1 : ℝ) ≤ ρ⁻¹ ^ m * ρ ^ k := by
      have hle : ρ ^ m ≤ ρ ^ k :=
        pow_le_pow_of_le_one (le_of_lt hρ_pos) (le_of_lt hρ_lt) (le_of_lt hkm)
      have hmul : ρ⁻¹ ^ m * ρ ^ m ≤ ρ⁻¹ ^ m * ρ ^ k :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (inv_nonneg.mpr (le_of_lt hρ_pos)) m)
      rwa [← mul_pow, inv_mul_cancel₀ (ne_of_gt hρ_pos), one_pow] at hmul
    calc a k ≤ a m := h1
      _ = a m * 1 := (mul_one _).symm
      _ ≤ a m * (ρ⁻¹ ^ m * ρ ^ k) := mul_le_mul_of_nonneg_left h2 (le_of_lt (hpos m))
      _ = a m * ρ⁻¹ ^ m * ρ ^ k := by ring

lemma abs_dSeq_le {a : ℕ → ℝ} {C ρ : ℝ} (hpos : ∀ k, 0 ≤ a k)
    (hdecay : ∀ k, a k ≤ C * ρ ^ k) (n : ℕ) :
    |dSeq a n| ≤ C * (1 + ρ) ^ n := by
  unfold dSeq
  calc |∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k|
      ≤ ∑ k ∈ Finset.range (n + 1), |(n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (C * ρ ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (hpos k)]
        exact mul_le_mul_of_nonneg_left (hdecay k) (Nat.cast_nonneg _)
    _ = C * ∑ k ∈ Finset.range (n + 1), ρ ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one]
        ring
    _ = C * (ρ + 1) ^ n := by rw [← add_pow]
    _ = C * (1 + ρ) ^ n := by rw [add_comm]

/-- Hockey-stick identity: `∑_{j=0}^m C(j + k, k) = C(m + k + 1, k + 1)`. -/
lemma sum_range_add_choose (m k : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (j + k).choose k = (m + k + 1).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
    have h2 : m + 1 + k = m + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (m + k + 1) k, add_comm]

lemma sum_antidiagonal_eq_sum_range (f : ℕ → ℕ → ℂ) (m : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, f kl.1 kl.2 =
      ∑ j ∈ Finset.range (m + 1), f j (m - j) := by
  refine Finset.sum_bij (fun kl _ => kl.1) ?_ ?_ ?_ ?_
  · intro kl hkl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [Finset.mem_range]; omega
  · intro kl₁ hkl₁ kl₂ hkl₂ heq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl₁ hkl₂
    ext
    · exact heq
    · omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨(j, m - j), ?_, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · intro kl hkl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    have : kl.2 = m - kl.1 := by omega
    rw [this]

lemma sum_antidiagonal_eq_sum_range_real (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, f kl.1 kl.2 =
      ∑ j ∈ Finset.range (m + 1), f j (m - j) := by
  refine Finset.sum_bij (fun kl _ => kl.1) ?_ ?_ ?_ ?_
  · intro kl hkl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [Finset.mem_range]; omega
  · intro kl₁ hkl₁ kl₂ hkl₂ heq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl₁ hkl₂
    ext
    · exact heq
    · omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨(j, m - j), ?_, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · intro kl hkl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    have : kl.2 = m - kl.1 := by omega
    rw [this]

/-- Positive real negative-binomial series `∑_{m≥0} C(m+k, k) r^m = (1 - r)^{-(k+1)}` for `0 ≤ r < 1`. -/
lemma hasSum_neg_binom_real (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => ((m + k).choose k : ℝ) * r ^ m) (((1 - r) ^ (k + 1))⁻¹) := by
  induction k with
  | zero =>
    simpa using hasSum_geometric_of_lt_one hr0 hr1
  | succ k ih =>
    have h0 := hasSum_geometric_of_lt_one hr0 hr1
    have hn_k : Summable (fun m : ℕ => ‖((m + k).choose k : ℝ) * r ^ m‖) :=
      ih.summable.norm
    have hn_0 : Summable (fun m : ℕ => ‖r ^ m‖) := h0.summable.norm
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn_k hn_0
    have hterm : ∀ m : ℕ,
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((kl.1 + k).choose k : ℝ) * r ^ kl.1) * r ^ kl.2 =
          ((m + (k + 1)).choose (k + 1) : ℝ) * r ^ m := by
      intro m
      rw [sum_antidiagonal_eq_sum_range_real (fun i j => (((i + k).choose k : ℝ) * r ^ i) * r ^ j) m]
      have h1 :
          ∑ j ∈ Finset.range (m + 1), ((j + k).choose k : ℝ) * r ^ j * r ^ (m - j) =
            (∑ j ∈ Finset.range (m + 1), ((j + k).choose k : ℝ)) * r ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjm]
      rw [h1, ← Nat.cast_sum, sum_range_add_choose, Nat.add_assoc]
    have hsum_anti : Summable (fun m : ℕ => ((m + (k + 1)).choose (k + 1) : ℝ) * r ^ m) := by
      refine summable_of_sum_range_le (c := ((1 - r) ^ (k + 1))⁻¹ * (1 - r)⁻¹)
        (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 m)) fun N => ?_
      have hle :
          ∑ m ∈ Finset.range N, ((m + (k + 1)).choose (k + 1) : ℝ) * r ^ m ≤
            (∑ i ∈ Finset.range N, ((i + k).choose k : ℝ) * r ^ i) *
              (∑ j ∈ Finset.range N, r ^ j) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hrewrite :
            ∑ m ∈ Finset.range N, ((m + (k + 1)).choose (k + 1) : ℝ) * r ^ m =
              ∑ m ∈ Finset.range N, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
                (((kl.1 + k).choose k : ℝ) * r ^ kl.1) * r ^ kl.2 := by
          refine Finset.sum_congr rfl fun m _ => (hterm m).symm
        rw [hrewrite, ← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro kl hkl
            rw [Finset.mem_biUnion] at hkl
            rcases hkl with ⟨m, hm, hklm⟩
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hklm
            rw [Finset.mem_range] at hm
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
          · intro kl _ _
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)) (pow_nonneg hr0 _)
        · intro m₁ _ m₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro kl h1 h2
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
          exact hne (by omega)
      have h1 : ∑ i ∈ Finset.range N, ((i + k).choose k : ℝ) * r ^ i ≤ ((1 - r) ^ (k + 1))⁻¹ := by
        rw [← ih.tsum_eq]
        exact ih.summable.sum_le_tsum (Finset.range N)
          (fun m _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 m))
      have h2 : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := by
        rw [← h0.tsum_eq]
        exact h0.summable.sum_le_tsum (Finset.range N) (fun m _ => pow_nonneg hr0 m)
      refine le_trans hle ?_
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun m _ => pow_nonneg hr0 m)
        (inv_nonneg.mpr (pow_nonneg (by linarith) _))
    have hval :
        ∑' m : ℕ, ((m + (k + 1)).choose (k + 1) : ℝ) * r ^ m = ((1 - r) ^ (k + 1 + 1))⁻¹ := by
      have h2 : ∑' m : ℕ, ((m + (k + 1)).choose (k + 1) : ℝ) * r ^ m =
          ∑' m : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
            (((kl.1 + k).choose k : ℝ) * r ^ kl.1) * r ^ kl.2 := by
        congr 1; ext m; exact (hterm m).symm
      rw [h2, ← hprod_eq, ih.tsum_eq, h0.tsum_eq, ← mul_inv, ← pow_succ]
    rw [← hval]
    exact hsum_anti.hasSum

/-- Complex negative-binomial series on `‖z‖ < 1`:
`∑_{m≥0} C(m+k, k) (-z)^m = (1 + z)^{-(k+1)}`. -/
lemma hasSum_neg_binom_complex (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => ((m + k).choose k : ℂ) * (-z) ^ m) (((1 + z) ^ (k + 1))⁻¹) := by
  have hnorm_sum : ∀ j, Summable (fun m : ℕ => ‖((m + j).choose j : ℂ) * (-z) ^ m‖) := by
    intro j
    have hr := (hasSum_neg_binom_real j (norm_nonneg z) hz).summable
    refine hr.congr fun m => ?_
    simp [norm_pow, norm_neg]
  induction k with
  | zero =>
    have hneg : ‖-z‖ < 1 := by simpa using hz
    have hs := hasSum_geometric_of_norm_lt_one hneg
    have heq : (1 - (-z))⁻¹ = ((1 + z) ^ (0 + 1))⁻¹ := by
      simp [sub_neg_eq_add]
    rw [heq] at hs
    simpa using hs
  | succ k ih =>
    have hneg : ‖-z‖ < 1 := by simpa using hz
    have h0 := hasSum_geometric_of_norm_lt_one hneg
    have hn_0 : Summable (fun m : ℕ => ‖(-z) ^ m‖) := by
      simpa [norm_pow, norm_neg] using summable_geometric_of_lt_one (norm_nonneg z) hz
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm_sum k) hn_0
    have hterm : ∀ m : ℕ,
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((kl.1 + k).choose k : ℂ) * (-z) ^ kl.1) * (-z) ^ kl.2 =
          ((m + (k + 1)).choose (k + 1) : ℂ) * (-z) ^ m := by
      intro m
      rw [sum_antidiagonal_eq_sum_range (fun i j => (((i + k).choose k : ℂ) * (-z) ^ i) * (-z) ^ j) m]
      have h1 :
          ∑ j ∈ Finset.range (m + 1), ((j + k).choose k : ℂ) * (-z) ^ j * (-z) ^ (m - j) =
            (∑ j ∈ Finset.range (m + 1), ((j + k).choose k : ℂ)) * (-z) ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjm]
      rw [h1, ← Nat.cast_sum, sum_range_add_choose, Nat.add_assoc]
    have hval :
        ∑' m : ℕ, ((m + (k + 1)).choose (k + 1) : ℂ) * (-z) ^ m = ((1 + z) ^ (k + 1 + 1))⁻¹ := by
      have h2 : ∑' m : ℕ, ((m + (k + 1)).choose (k + 1) : ℂ) * (-z) ^ m =
          ∑' m : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
            (((kl.1 + k).choose k : ℂ) * (-z) ^ kl.1) * (-z) ^ kl.2 := by
        congr 1; ext m; exact (hterm m).symm
      rw [h2, ← hprod_eq, ih.tsum_eq, h0.tsum_eq, sub_neg_eq_add, ← mul_inv, ← pow_succ]
    rw [← hval]
    exact (Summable.of_norm (hnorm_sum (k + 1))).hasSum

/-- Analytic function `G(s) = ∑' k, a k / (s + 1)^(k + 1)` on `{s | ρ < ‖s + 1‖}`. -/
noncomputable def Gfun (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (a k : ℂ) / (s + 1) ^ (k + 1)

/-- Laurent series `Glaur(s) = ∑' n, dSeq a n / s^(n + 1)` on `{s | R₀ < ‖s‖}`. -/
noncomputable def Glaur (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (dSeq a n : ℂ) / s ^ (n + 1)

lemma differentiableOn_Gfun {a : ℕ → ℝ} {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ)
    (hpos : ∀ k, 0 ≤ a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k) :
    DifferentiableOn ℂ (Gfun a) {s : ℂ | ρ < ‖s + 1‖} := by
  intro s hs
  have hs' : ρ < ‖s + 1‖ := hs
  obtain ⟨ρ', hρ_lt, hρ'_lt⟩ : ∃ ρ' : ℝ, ρ < ρ' ∧ ρ' < ‖s + 1‖ :=
    ⟨(ρ + ‖s + 1‖) / 2, by linarith, by linarith⟩
  have hρ'_pos : 0 < ρ' := lt_trans hρ0 hρ_lt
  set U : Set ℂ := {w : ℂ | ρ' < ‖w + 1‖}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
  have hdiffU : DifferentiableOn ℂ (Gfun a) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => C / ρ' * (ρ / ρ') ^ k) ?_ ?_ hU_open ?_
    · exact (summable_geometric_of_lt_one (div_nonneg (le_of_lt hρ0) (le_of_lt hρ'_pos))
        ((div_lt_one hρ'_pos).mpr hρ_lt)).mul_left (C / ρ')
    · intro k w hw
      have hw' : ρ' < ‖w + 1‖ := hw
      have hw0 : w + 1 ≠ 0 := by
        intro h0
        have : ‖w + 1‖ = 0 := by simp [h0]
        linarith
      have h1 : DifferentiableAt ℂ (fun _ : ℂ => (a k : ℂ)) w := differentiableAt_const _
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (z + 1) ^ (k + 1)) w :=
        (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).pow (k + 1)
      exact (h1.div h2 (pow_ne_zero _ hw0)).differentiableWithinAt
    · intro k w hw
      have hw' : ρ' < ‖w + 1‖ := hw
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos k), norm_pow]
      calc a k / ‖w + 1‖ ^ (k + 1)
          ≤ (C * ρ ^ k) / ρ' ^ (k + 1) :=
            div_le_div₀ (mul_nonneg (le_of_lt hC) (pow_nonneg (le_of_lt hρ0) k))
              (hdecay k) (pow_pos hρ'_pos _) (pow_le_pow_left₀ (le_of_lt hρ'_pos) (le_of_lt hw') _)
        _ = C / ρ' * (ρ / ρ') ^ k := by rw [pow_succ', div_pow]; ring
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hρ'_lt)).differentiableWithinAt

lemma differentiableOn_Glaur {c : ℕ → ℝ} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hbound : ∀ n, |c n| ≤ M * r ^ n) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) / s ^ (n + 1)) {s : ℂ | r < ‖s‖} := by
  intro s hs
  have hs' : r < ‖s‖ := hs
  obtain ⟨r', hr_lt, hr'_lt⟩ : ∃ r' : ℝ, r < r' ∧ r' < ‖s‖ :=
    ⟨(r + ‖s‖) / 2, by linarith, by linarith⟩
  have hr'_pos : 0 < r' := lt_trans hr hr_lt
  set U : Set ℂ := {w : ℂ | r' < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hdiffU : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) / s ^ (n + 1)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ => M / r' * (r / r') ^ n) ?_ ?_ hU_open ?_
    · exact (summable_geometric_of_lt_one (div_nonneg (le_of_lt hr) (le_of_lt hr'_pos))
        ((div_lt_one hr'_pos).mpr hr_lt)).mul_left (M / r')
    · intro n w hw
      have hw' : r' < ‖w‖ := hw
      have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw'; linarith
      have h1 : DifferentiableAt ℂ (fun _ : ℂ => (c n : ℂ)) w := differentiableAt_const _
      have h2 : DifferentiableAt ℂ (fun z : ℂ => z ^ (n + 1)) w :=
        differentiableAt_id.pow (n + 1)
      exact (h1.div h2 (pow_ne_zero _ hw0)).differentiableWithinAt
    · intro n w hw
      have hw' : r' < ‖w‖ := hw
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc |c n| / ‖w‖ ^ (n + 1)
          ≤ (M * r ^ n) / r' ^ (n + 1) :=
            div_le_div₀ (mul_nonneg hM (pow_nonneg (le_of_lt hr) n))
              (hbound n) (pow_pos hr'_pos _) (pow_le_pow_left₀ (le_of_lt hr'_pos) (le_of_lt hw') _)
        _ = M / r' * (r / r') ^ n := by rw [pow_succ', div_pow]; ring
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hr'_lt)).differentiableWithinAt

/-- For `1 + ρ < ‖s‖`, `Gfun a s = Glaur a s` via binomial expansion and Fubini. -/
lemma Gfun_eq_Glaur_of_gt {a : ℕ → ℝ} {C ρ : ℝ} (_hC : 0 < C) (hρ0 : 0 < ρ)
    (hpos : ∀ k, 0 ≤ a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k)
    {s : ℂ} (hs : 1 + ρ < ‖s‖) :
    Gfun a s = Glaur a s := by
  have hs_gt1 : 1 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs_gt1; linarith
  have hinv_lt : ‖s⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hs_gt1
  let F : ℕ → ℕ → ℂ := fun k n =>
    if k ≤ n then ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k) * (a k : ℂ)) / s ^ (n + 1) else 0
  have hrow : ∀ k : ℕ, HasSum (F k) ((a k : ℂ) / (s + 1) ^ (k + 1)) := by
    intro k
    have hnb := hasSum_neg_binom_complex k hinv_lt
    have hmul := hnb.mul_left ((a k : ℂ) / s ^ (k + 1))
    have hval : (a k : ℂ) / s ^ (k + 1) * ((1 + s⁻¹) ^ (k + 1))⁻¹ =
        (a k : ℂ) / (s + 1) ^ (k + 1) := by
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← mul_pow]
      have h1 : s * (1 + s⁻¹) = s + 1 := by
        rw [mul_add, mul_one, mul_inv_cancel₀ hs0]
      rw [h1, ← div_eq_mul_inv]
    rw [hval] at hmul
    rw [← hasSum_nat_add_iff' k]
    have hpref : ∑ i ∈ Finset.range k, F k i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [F, hilt]
    rw [hpref, sub_zero]
    refine hmul.congr_fun fun m => ?_
    simp only [F, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
    have hpow : (-s⁻¹) ^ m = (-1 : ℂ) ^ m / s ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow, div_eq_mul_inv]
    rw [hpow, pow_add, pow_succ]
    ring
  have hcol : ∀ n : ℕ, HasSum (fun k => F k n) ((dSeq a n : ℂ) / s ^ (n + 1)) := by
    intro n
    have hfin : ∀ k ∉ Finset.range (n + 1), F k n = 0 := by
      intro k hk
      have hgt : ¬ k ≤ n := by rw [Finset.mem_range] at hk; omega
      simp [F, hgt]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), F k n = (dSeq a n : ℂ) / s ^ (n + 1) := by
      unfold dSeq
      rw [Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [F, hkle, ite_true]
      push_cast
      ring
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hfin
  have hnorm_uncurry : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖) := by
    have hcol_norm : ∀ n : ℕ,
        HasSum (fun k : ℕ => ‖F k n‖)
          (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k / ‖s‖ ^ (n + 1)) := by
      intro n
      have hfin : ∀ k ∉ Finset.range (n + 1), ‖F k n‖ = 0 := by
        intro k hk
        have hgt : ¬ k ≤ n := by rw [Finset.mem_range] at hk; omega
        simp [F, hgt]
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), ‖F k n‖ =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k / ‖s‖ ^ (n + 1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [F, hkle, ite_true, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          mul_one, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos k)]
      exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hfin
    have houter : Summable (fun n : ℕ =>
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k / ‖s‖ ^ (n + 1)) := by
      have hgeo : Summable (fun n : ℕ => C / ‖s‖ * ((1 + ρ) / ‖s‖) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg (by linarith) (by linarith))
          ((div_lt_one (by linarith)).mpr hs)).mul_left (C / ‖s‖)
      refine Summable.of_nonneg_of_le
        (fun n => Finset.sum_nonneg fun k _ =>
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpos k)) (pow_nonneg (norm_nonneg s) _))
        (fun n => ?_) hgeo
      rw [← Finset.sum_div]
      have hnum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k ≤ C * (1 + ρ) ^ n := by
        calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k
            ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (C * ρ ^ k) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hdecay k) (Nat.cast_nonneg _)
          _ = C * ∑ k ∈ Finset.range (n + 1), ρ ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]; ring
          _ = C * (1 + ρ) ^ n := by rw [← add_pow, add_comm]
      calc (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k) / ‖s‖ ^ (n + 1)
          ≤ (C * (1 + ρ) ^ n) / ‖s‖ ^ (n + 1) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg (norm_nonneg s) _)
        _ = C / ‖s‖ * ((1 + ρ) / ‖s‖) ^ n := by rw [pow_succ', div_pow]; ring
    have houter_tsum : Summable (fun n : ℕ => ∑' k : ℕ, ‖F k n‖) :=
      houter.congr fun n => (hcol_norm n).tsum_eq.symm
    have hprod_swap : Summable (fun p : ℕ × ℕ => ‖F p.2 p.1‖) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖F p.2 p.1‖)
        (fun _ => norm_nonneg _)).mpr ⟨fun n => (hcol_norm n).summable, houter_tsum⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  have hF_uncurry : Summable (Function.uncurry F) := Summable.of_norm hnorm_uncurry
  unfold Gfun Glaur
  have h1 : (∑' k : ℕ, (a k : ℂ) / (s + 1) ^ (k + 1)) = ∑' k : ℕ, ∑' n : ℕ, F k n := by
    congr 1; ext k; exact (hrow k).tsum_eq.symm
  have h2 : (∑' n : ℕ, (dSeq a n : ℂ) / s ^ (n + 1)) = ∑' n : ℕ, ∑' k : ℕ, F k n := by
    congr 1; ext n; exact (hcol n).tsum_eq.symm
  rw [h1, h2]
  exact (Summable.tsum_comm' hF_uncurry (fun k => (hrow k).summable) (fun n => (hcol n).summable)).symm

/-- Axis-aligned vertical/horizontal segment path-connectedness of `{s | r₁ < ‖s‖ ∧ r₂ < ‖s + 1‖}`. -/
lemma isPreconnected_compl_two_closedBalls (r₁ r₂ : ℝ) :
    IsPreconnected {s : ℂ | r₁ < ‖s‖ ∧ r₂ < ‖s + 1‖} := by
  let Ω : Set ℂ := {s : ℂ | r₁ < ‖s‖ ∧ r₂ < ‖s + 1‖}
  let M : ℝ := max (max r₁ (r₂ + 1)) 0 + 2
  have hM1 : r₁ < M := by
    change r₁ < max (max r₁ (r₂ + 1)) 0 + 2
    linarith [le_max_left r₁ (r₂ + 1), le_max_left (max r₁ (r₂ + 1)) 0]
  have hM2 : r₂ + 1 < M := by
    change r₂ + 1 < max (max r₁ (r₂ + 1)) 0 + 2
    linarith [le_max_right r₁ (r₂ + 1), le_max_left (max r₁ (r₂ + 1)) 0]
  have hM0 : 0 < M := by
    change 0 < max (max r₁ (r₂ + 1)) 0 + 2
    linarith [le_max_right (max r₁ (r₂ + 1)) 0]
  have hmem_of_im : ∀ z : ℂ, M ≤ |z.im| → z ∈ Ω := fun z hz => by
    refine ⟨lt_of_lt_of_le hM1 (le_trans hz (abs_im_le_norm z)), ?_⟩
    have him : (z + 1).im = z.im := by simp
    have h1 : M ≤ ‖z + 1‖ := le_trans hz (by rw [← him]; exact abs_im_le_norm (z + 1))
    linarith
  have hmem_of_re : ∀ z : ℂ, M ≤ z.re → z ∈ Ω := fun z hz => by
    have hz0 : 0 ≤ z.re := le_trans (le_of_lt hM0) hz
    have h1 : M ≤ ‖z‖ := le_trans hz (by rw [← abs_of_nonneg hz0]; exact abs_re_le_norm z)
    have h2 : M + 1 ≤ ‖z + 1‖ := by
      have hre : (z + 1).re = z.re + 1 := by simp
      have hpos : 0 ≤ (z + 1).re := by linarith
      calc M + 1 ≤ (z + 1).re := by linarith
        _ = |(z + 1).re| := (abs_of_nonneg hpos).symm
        _ ≤ ‖z + 1‖ := abs_re_le_norm (z + 1)
    exact ⟨lt_of_lt_of_le hM1 h1, by linarith⟩
  have hbase : (M : ℂ) ∈ Ω := hmem_of_re (M : ℂ) (by simp)
  have seg : ∀ a b : ℂ, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + (t : ℂ) * (b - a) ∈ Ω) →
      JoinedIn Ω a b := by
    intro a b hab
    refine ⟨⟨⟨fun t : unitInterval => a + ((t : ℝ) : ℂ) * (b - a),
      by fun_prop⟩, by simp, by simp⟩, fun t => hab t t.2.1 t.2.2⟩
  have seg_re : ∀ (a b : ℂ) (t : ℝ), (a + (t : ℂ) * (b - a)).re = a.re + t * (b.re - a.re) := by
    intro a b t
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
    ring
  have seg_im : ∀ (a b : ℂ) (t : ℝ), (a + (t : ℂ) * (b - a)).im = a.im + t * (b.im - a.im) := by
    intro a b t
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
    ring
  have hjoin : ∀ z ∈ Ω, JoinedIn Ω z (M : ℂ) := by
    intro z hz
    by_cases him : 0 ≤ z.im
    · let y₁ : ℝ := max z.im M
      let z₁ : ℂ := ⟨z.re, y₁⟩
      let z₂ : ℂ := ⟨M, y₁⟩
      have h1 : JoinedIn Ω z z₁ := seg z z₁ fun t ht0 ht1 => by
        let w : ℂ := z + (t : ℂ) * (z₁ - z)
        have hw_re : w.re = z.re := by rw [seg_re]; change z.re + t * (z.re - z.re) = z.re; ring
        have hw_im : w.im = z.im + t * (y₁ - z.im) := seg_im z z₁ t
        have hy_ge : z.im ≤ w.im := by
          rw [hw_im]
          have : 0 ≤ y₁ - z.im := sub_nonneg.mpr (le_max_left _ _)
          nlinarith
        have hsq1 : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hw_re]
          nlinarith
        have hsq2 : ‖z + 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hw_re]
          nlinarith
        have hle1 : ‖z‖ ≤ ‖w‖ := by nlinarith [norm_nonneg z, norm_nonneg w]
        have hle2 : ‖z + 1‖ ≤ ‖w + 1‖ := by nlinarith [norm_nonneg (z + 1), norm_nonneg (w + 1)]
        exact ⟨lt_of_lt_of_le hz.1 hle1, lt_of_lt_of_le hz.2 hle2⟩
      have h2 : JoinedIn Ω z₁ z₂ := seg z₁ z₂ fun t ht0 ht1 => by
        refine hmem_of_im _ ?_
        have him2 : (z₁ + (t : ℂ) * (z₂ - z₁)).im = y₁ := by
          rw [seg_im]; change y₁ + t * (y₁ - y₁) = y₁; ring
        rw [him2, abs_of_nonneg (le_trans (le_of_lt hM0) (le_max_right _ _))]
        exact le_max_right _ _
      have h3 : JoinedIn Ω z₂ (M : ℂ) := seg z₂ (M : ℂ) fun t ht0 ht1 => by
        refine hmem_of_re _ ?_
        rw [seg_re]; change M ≤ M + t * ((M : ℂ).re - M)
        rw [Complex.ofReal_re]; linarith
      exact (h1.trans h2).trans h3
    · push Not at him
      let y₁ : ℝ := min z.im (-M)
      let z₁ : ℂ := ⟨z.re, y₁⟩
      let z₂ : ℂ := ⟨M, y₁⟩
      have h1 : JoinedIn Ω z z₁ := seg z z₁ fun t ht0 ht1 => by
        let w : ℂ := z + (t : ℂ) * (z₁ - z)
        have hw_re : w.re = z.re := by rw [seg_re]; change z.re + t * (z.re - z.re) = z.re; ring
        have hw_im : w.im = z.im + t * (y₁ - z.im) := seg_im z z₁ t
        have hy_le : w.im ≤ z.im := by
          rw [hw_im]
          have : y₁ - z.im ≤ 0 := sub_nonpos.mpr (min_le_left _ _)
          nlinarith
        have hsq1 : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hw_re]
          nlinarith
        have hsq2 : ‖z + 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hw_re]
          nlinarith
        have hle1 : ‖z‖ ≤ ‖w‖ := by nlinarith [norm_nonneg z, norm_nonneg w]
        have hle2 : ‖z + 1‖ ≤ ‖w + 1‖ := by nlinarith [norm_nonneg (z + 1), norm_nonneg (w + 1)]
        exact ⟨lt_of_lt_of_le hz.1 hle1, lt_of_lt_of_le hz.2 hle2⟩
      have h2 : JoinedIn Ω z₁ z₂ := seg z₁ z₂ fun t ht0 ht1 => by
        refine hmem_of_im _ ?_
        have him2 : (z₁ + (t : ℂ) * (z₂ - z₁)).im = y₁ := by
          rw [seg_im]; change y₁ + t * (y₁ - y₁) = y₁; ring
        have hy_neg : y₁ ≤ -M := min_le_right _ _
        rw [him2, abs_of_nonpos (by linarith)]
        linarith
      have h3 : JoinedIn Ω z₂ (M : ℂ) := seg z₂ (M : ℂ) fun t ht0 ht1 => by
        refine hmem_of_re _ ?_
        rw [seg_re]; change M ≤ M + t * ((M : ℂ).re - M)
        rw [Complex.ofReal_re]; linarith
      exact (h1.trans h2).trans h3
  have hpc : IsPathConnected Ω := ⟨(M : ℂ), hbase, fun z hz => (hjoin z hz).symm⟩
  exact hpc.isConnected.isPreconnected

/-- Set of positive growth radii `r` for `dSeq a`. -/
def growthSet (a : ℕ → ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ∃ M : ℝ, ∀ n : ℕ, |dSeq a n| ≤ M * r ^ n}

/-- Exact singularity radius `R₀ = sInf (growthSet a)`. -/
noncomputable def singRadius (a : ℕ → ℝ) : ℝ :=
  sInf (growthSet a)

lemma growthSet_nonempty {a : ℕ → ℝ} {C ρ : ℝ} (hρ0 : 0 < ρ)
    (hpos : ∀ k, 0 ≤ a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k) :
    (growthSet a).Nonempty :=
  ⟨1 + ρ, by linarith, C, abs_dSeq_le hpos hdecay⟩

lemma growthSet_bddBelow (a : ℕ → ℝ) : BddBelow (growthSet a) :=
  ⟨0, fun _ hr => le_of_lt hr.1⟩

lemma singRadius_le {a : ℕ → ℝ} {C ρ : ℝ} (hρ0 : 0 < ρ)
    (hpos : ∀ k, 0 ≤ a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k) :
    singRadius a ≤ 1 + ρ :=
  csInf_le (growthSet_bddBelow a) ⟨by linarith, C, abs_dSeq_le hpos hdecay⟩

/-- For every `r > singRadius a`, `|dSeq a n| ≤ M * r ^ n` for some `M ≥ 0`. -/
lemma exists_growth_bound_of_gt {a : ℕ → ℝ} {C ρ r : ℝ} (hρ0 : 0 < ρ)
    (hpos : ∀ k, 0 ≤ a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k)
    (hr : singRadius a < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |dSeq a n| ≤ M * r ^ n := by
  have hne := growthSet_nonempty hρ0 hpos hdecay
  rcases exists_lt_of_csInf_lt hne hr with ⟨r', hr'_mem, hr'_lt⟩
  rcases hr'_mem with ⟨hr'_pos, M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  calc |dSeq a n| ≤ M * r' ^ n := hM n
    _ ≤ max M 0 * r' ^ n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hr'_pos) n)
    _ ≤ max M 0 * r ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hr'_pos) (le_of_lt hr'_lt) n)
        (le_max_right _ _)

/-- If `0 < r < singRadius a`, then `|dSeq a n| / r^n` is unbounded even for `n ≥ N`. -/
lemma exists_large_dSeq_of_lt {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 < r)
    (hr : r < singRadius a) (N : ℕ) (B : ℝ) :
    ∃ n : ℕ, N ≤ n ∧ B * r ^ n < |dSeq a n| := by
  have hnotmem : r ∉ growthSet a := fun hmem =>
    not_lt.mpr (csInf_le (growthSet_bddBelow a) hmem) hr
  let B' : ℝ := max B (∑ k ∈ Finset.range N, |dSeq a k| / r ^ k)
  have hnot : ¬ ∀ n : ℕ, |dSeq a n| ≤ B' * r ^ n := fun hall => hnotmem ⟨hr0, B', hall⟩
  push Not at hnot
  rcases hnot with ⟨n, hn⟩
  have hNle : N ≤ n := by
    by_contra hlt
    push Not at hlt
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hlt
    have hle1 : |dSeq a n| / r ^ n ≤ ∑ k ∈ Finset.range N, |dSeq a k| / r ^ k :=
      Finset.single_le_sum (fun k _ => div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr0) k)) hmem
    have hle2 : |dSeq a n| / r ^ n ≤ B' := le_trans hle1 (le_max_right _ _)
    have hle3 : |dSeq a n| ≤ B' * r ^ n := (div_le_iff₀ (pow_pos hr0 n)).mp hle2
    linarith
  refine ⟨n, hNle, ?_⟩
  have hBle : B * r ^ n ≤ B' * r ^ n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hr0) n)
  linarith

/-- Lower bound `1 - ρ ≤ singRadius a` via analytic continuation and Liouville's theorem. -/
lemma one_sub_rho_le_singRadius {a : ℕ → ℝ} {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hpos : ∀ k, 0 < a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k) :
    1 - ρ ≤ singRadius a := by
  by_contra hlt
  push Not at hlt
  have hpos0 : ∀ k, 0 ≤ a k := fun k => le_of_lt (hpos k)
  have hR_nonneg : 0 ≤ singRadius a := le_csInf (growthSet_nonempty hρ0 hpos0 hdecay)
    (fun x hx => le_of_lt hx.1)
  obtain ⟨r, hR_lt_r, hr_lt⟩ : ∃ r : ℝ, singRadius a < r ∧ r < 1 - ρ :=
    ⟨(singRadius a + (1 - ρ)) / 2, by linarith, by linarith⟩
  have hr_pos : 0 < r := by linarith
  rcases exists_growth_bound_of_gt hρ0 hpos0 hdecay hR_lt_r with ⟨M, hM0, hM⟩
  let _ := Classical.decPred (fun s : ℂ => r < ‖s‖)
  let H : ℂ → ℂ := fun s => if r < ‖s‖ then Glaur a s else Gfun a s
  have hΩ_pre : IsPreconnected {s : ℂ | r < ‖s‖ ∧ ρ < ‖s + 1‖} :=
    isPreconnected_compl_two_closedBalls r ρ
  have hΩ_open : IsOpen {s : ℂ | r < ‖s‖ ∧ ρ < ‖s + 1‖} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))
  have hdiffG : DifferentiableOn ℂ (Gfun a) {s : ℂ | ρ < ‖s + 1‖} :=
    differentiableOn_Gfun hC hρ0 hpos0 hdecay
  have hdiffL : DifferentiableOn ℂ (Glaur a) {s : ℂ | r < ‖s‖} :=
    differentiableOn_Glaur hM0 hr_pos hM
  have hEqOn : Set.EqOn (Gfun a) (Glaur a) {s : ℂ | r < ‖s‖ ∧ ρ < ‖s + 1‖} := by
    have hAnG : AnalyticOnNhd ℂ (Gfun a) {s : ℂ | r < ‖s‖ ∧ ρ < ‖s + 1‖} :=
      (hdiffG.mono (fun _ h => h.2)).analyticOnNhd hΩ_open
    have hAnL : AnalyticOnNhd ℂ (Glaur a) {s : ℂ | r < ‖s‖ ∧ ρ < ‖s + 1‖} :=
      (hdiffL.mono (fun _ h => h.1)).analyticOnNhd hΩ_open
    let z₀ : ℂ := ((2 + ρ : ℝ) : ℂ)
    have hz₀_norm : ‖z₀‖ = 2 + ρ := by
      change ‖((2 + ρ : ℝ) : ℂ)‖ = 2 + ρ
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hz₀_mem : z₀ ∈ {s : ℂ | r < ‖s‖ ∧ ρ < ‖s + 1‖} := by
      refine ⟨by linarith, ?_⟩
      have h1 : ‖z₀ + 1‖ = 3 + ρ := by
        have : z₀ + 1 = ((3 + ρ : ℝ) : ℂ) := by
          change ((2 + ρ : ℝ) : ℂ) + 1 = ((3 + ρ : ℝ) : ℂ)
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hev : Gfun a =ᶠ[𝓝 z₀] Glaur a := by
      have hopen : IsOpen {s : ℂ | 1 + ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
      have hz₀_big : z₀ ∈ {s : ℂ | 1 + ρ < ‖s‖} := by show 1 + ρ < ‖z₀‖; linarith
      exact Filter.eventually_of_mem (hopen.mem_nhds hz₀_big)
        (fun s hs => Gfun_eq_Glaur_of_gt hC hρ0 hpos0 hdecay hs)
    exact hAnG.eqOn_of_preconnected_of_eventuallyEq hAnL hΩ_pre hz₀_mem hev
  have hH_L : ∀ s, r < ‖s‖ → H s = Glaur a s := fun s hs => by simp [H, hs]
  have hH_G : ∀ s, ρ < ‖s + 1‖ → H s = Gfun a s := fun s hs => by
    by_cases h1 : r < ‖s‖
    · simp only [H, h1, ite_true]
      exact (hEqOn ⟨h1, hs⟩).symm
    · simp [H, h1]
  have hH_diff : Differentiable ℂ H := by
    intro s
    by_cases h1 : r < ‖s‖
    · have hopen : IsOpen {w : ℂ | r < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hda : DifferentiableAt ℂ (Glaur a) s := hdiffL.differentiableAt (hopen.mem_nhds h1)
      refine hda.congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (hopen.mem_nhds h1) (fun w hw => hH_L w hw)
    · have h2 : ρ < ‖s + 1‖ := by
        push Not at h1
        have htri : (1 : ℝ) ≤ ‖s‖ + ‖s + 1‖ := by
          calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
            _ = ‖(s + 1) - s‖ := congrArg norm (by ring)
            _ ≤ ‖s + 1‖ + ‖s‖ := norm_sub_le _ _
            _ = ‖s‖ + ‖s + 1‖ := add_comm _ _
        linarith
      have hopen : IsOpen {w : ℂ | ρ < ‖w + 1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
      have hda : DifferentiableAt ℂ (Gfun a) s := hdiffG.differentiableAt (hopen.mem_nhds h2)
      refine hda.congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (hopen.mem_nhds h2) (fun w hw => hH_G w hw)
  have hH_bdd : Bornology.IsBounded (Set.range H) := by
    have hcomp : IsCompact (H '' Metric.closedBall (0 : ℂ) (r + 1)) :=
      (isCompact_closedBall (0 : ℂ) (r + 1)).image hH_diff.continuous
    rcases hcomp.isBounded.subset_closedBall (0 : ℂ) with ⟨B₁, hB₁⟩
    let B₂ : ℝ := M * (r + 1)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max B₁ (max B₂ 0), ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hs : ‖s‖ ≤ r + 1
    · have hmem : H s ∈ Metric.closedBall (0 : ℂ) B₁ :=
        hB₁ ⟨s, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact le_trans hmem (le_max_left _ _)
    · push Not at hs
      have hsr : r < ‖s‖ := by linarith
      rw [hH_L s hsr]
      have htsum_le : ‖Glaur a s‖ ≤ B₂ := by
        unfold Glaur
        have hgeo : Summable (fun n : ℕ => M / (r + 1) * (r / (r + 1)) ^ n) :=
          (summable_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (by linarith))
            ((div_lt_one (by linarith)).mpr (by linarith))).mul_left (M / (r + 1))
        have hle_term : ∀ n : ℕ, ‖(dSeq a n : ℂ) / s ^ (n + 1)‖ ≤ M / (r + 1) * (r / (r + 1)) ^ n := by
          intro n
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          calc |dSeq a n| / ‖s‖ ^ (n + 1)
              ≤ (M * r ^ n) / (r + 1) ^ (n + 1) :=
                div_le_div₀ (mul_nonneg hM0 (pow_nonneg (le_of_lt hr_pos) n))
                  (hM n) (pow_pos (by linarith) _)
                  (pow_le_pow_left₀ (by linarith) (le_of_lt hs) _)
            _ = M / (r + 1) * (r / (r + 1)) ^ n := by
                rw [pow_succ', div_pow, div_eq_mul_inv, mul_inv]; ring
        have hsum_n : Summable (fun n : ℕ => ‖(dSeq a n : ℂ) / s ^ (n + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hgeo
        calc ‖∑' n : ℕ, (dSeq a n : ℂ) / s ^ (n + 1)‖
            ≤ ∑' n : ℕ, ‖(dSeq a n : ℂ) / s ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsum_n
          _ ≤ ∑' n : ℕ, M / (r + 1) * (r / (r + 1)) ^ n :=
              hsum_n.tsum_le_tsum hle_term hgeo
          _ = M / (r + 1) * (1 - r / (r + 1))⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (by linarith))
                ((div_lt_one (by linarith)).mpr (by linarith))]
          _ = M := by
              have hne : r + 1 ≠ 0 := by linarith
              field_simp [hne]
              ring
          _ ≤ M * (r + 1) := by nlinarith
      exact le_trans htsum_le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hconst : ∀ s : ℂ, H s = H 0 := fun s => hH_diff.apply_eq_apply_of_bounded hH_bdd s 0
  have hH0 : H 0 = 0 := by
    by_contra hne0
    let eps : ℝ := ‖H 0‖
    have heps : 0 < eps := norm_pos_iff.mpr hne0
    obtain ⟨R, hRr, hR2r, hR_big⟩ : ∃ R : ℝ, r < R ∧ 2 * r < R ∧ 2 * M / eps + 1 ≤ R :=
      ⟨max (2 * r + 1) (2 * M / eps + 2 * r + 1),
        by linarith [le_max_left (2 * r + 1) (2 * M / eps + 2 * r + 1)],
        by linarith [le_max_left (2 * r + 1) (2 * M / eps + 2 * r + 1)],
        by linarith [le_max_right (2 * r + 1) (2 * M / eps + 2 * r + 1)]⟩
    have hR0 : 0 < R := by linarith
    have hH_val : ‖H (R : ℂ)‖ = eps := by rw [hconst (R : ℂ)]
    have hR_norm : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR0]
    have hbound_R : ‖H (R : ℂ)‖ ≤ 2 * M / R := by
      rw [hH_L (R : ℂ) (by rw [hR_norm]; exact hRr)]
      unfold Glaur
      have hrR_lt : r / R < 1 := (div_lt_one hR0).mpr hRr
      have hgeo : Summable (fun n : ℕ => M / R * (r / R) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (le_of_lt hR0)) hrR_lt).mul_left (M / R)
      have hle_t : ∀ n : ℕ, ‖(dSeq a n : ℂ) / (R : ℂ) ^ (n + 1)‖ ≤ M / R * (r / R) ^ n := by
        intro n
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hR_norm]
        calc |dSeq a n| / R ^ (n + 1)
            ≤ (M * r ^ n) / R ^ (n + 1) := div_le_div_of_nonneg_right (hM n) (pow_nonneg (le_of_lt hR0) _)
          _ = M / R * (r / R) ^ n := by rw [pow_succ', div_pow]; ring
      have hsn : Summable (fun n : ℕ => ‖(dSeq a n : ℂ) / (R : ℂ) ^ (n + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_t hgeo
      calc ‖∑' n : ℕ, (dSeq a n : ℂ) / (R : ℂ) ^ (n + 1)‖
          ≤ ∑' n : ℕ, ‖(dSeq a n : ℂ) / (R : ℂ) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' n : ℕ, M / R * (r / R) ^ n := hsn.tsum_le_tsum hle_t hgeo
        _ = M / R * (1 - r / R)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (le_of_lt hR0)) hrR_lt]
        _ = M / (R - r) := by
            have hRne : R ≠ 0 := ne_of_gt hR0
            have hRrne : R - r ≠ 0 := by linarith
            field_simp [hRne, hRrne]
        _ ≤ 2 * M / R := by
            rw [div_le_div_iff₀ (by linarith) hR0]
            nlinarith
    have hlt_eps : 2 * M / R < eps := by
      rw [div_lt_iff₀ hR0]
      have hmul : (2 * M / eps + 1) * eps ≤ R * eps :=
        mul_le_mul_of_nonneg_right hR_big (le_of_lt heps)
      have hsimp : (2 * M / eps + 1) * eps = 2 * M + eps := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt heps), one_mul]
      linarith
    linarith
  obtain ⟨R, hRr, hR2r, hR_big⟩ : ∃ R : ℝ, r < R ∧ 2 * r < R ∧ 2 * M * r / a 0 + 1 ≤ R :=
    ⟨max (2 * r + 1) (2 * M * r / a 0 + 2 * r + 1),
      by linarith [le_max_left (2 * r + 1) (2 * M * r / a 0 + 2 * r + 1)],
      by linarith [le_max_left (2 * r + 1) (2 * M * r / a 0 + 2 * r + 1)],
      by linarith [le_max_right (2 * r + 1) (2 * M * r / a 0 + 2 * r + 1)]⟩
  have hR0 : 0 < R := by linarith
  have hR_norm : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR0]
  have hG0 : Glaur a (R : ℂ) = 0 := by
    rw [← hH_L (R : ℂ) (by rw [hR_norm]; exact hRr), hconst (R : ℂ), hH0]
  have hgeo_R : Summable (fun n : ℕ => M / R * (r / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (le_of_lt hR0))
      ((div_lt_one hR0).mpr hRr)).mul_left (M / R)
  have hsum_R : Summable (fun n : ℕ => (dSeq a n : ℂ) / (R : ℂ) ^ (n + 1)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeo_R)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hR_norm]
    calc |dSeq a n| / R ^ (n + 1) ≤ (M * r ^ n) / R ^ (n + 1) :=
          div_le_div_of_nonneg_right (hM n) (pow_nonneg (le_of_lt hR0) _)
      _ = M / R * (r / R) ^ n := by rw [pow_succ', div_pow]; ring
  have hsplit : Glaur a (R : ℂ) = (a 0 : ℂ) / (R : ℂ) +
      ∑' n : ℕ, (dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2) := by
    unfold Glaur
    rw [hsum_R.tsum_eq_zero_add]
    simp [dSeq_zero]
  have htail_eq : (a 0 : ℂ) / (R : ℂ) = -(∑' n : ℕ, (dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2)) := by
    rw [hsplit] at hG0
    exact eq_neg_of_add_eq_zero_left hG0
  have hnorm_lhs : ‖(a 0 : ℂ) / (R : ℂ)‖ = a 0 / R := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos 0), hR_norm]
  have htail_bound : ‖∑' n : ℕ, (dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2)‖ ≤ 2 * M * r / R ^ 2 := by
    have hgeo2 : Summable (fun n : ℕ => (M * r / R ^ 2) * (r / R) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (le_of_lt hR0))
        ((div_lt_one hR0).mpr hRr)).mul_left (M * r / R ^ 2)
    have hle2 : ∀ n : ℕ, ‖(dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2)‖ ≤
        (M * r / R ^ 2) * (r / R) ^ n := by
      intro n
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hR_norm]
      calc |dSeq a (n + 1)| / R ^ (n + 2)
          ≤ (M * r ^ (n + 1)) / R ^ (n + 2) :=
            div_le_div_of_nonneg_right (hM (n + 1)) (pow_nonneg (le_of_lt hR0) _)
        _ = (M * r / R ^ 2) * (r / R) ^ n := by
            rw [pow_succ, pow_add, div_pow]
            ring
    have hsn2 : Summable (fun n : ℕ => ‖(dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle2 hgeo2
    calc ‖∑' n : ℕ, (dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖(dSeq a (n + 1) : ℂ) / (R : ℂ) ^ (n + 2)‖ := norm_tsum_le_tsum_norm hsn2
      _ ≤ ∑' n : ℕ, (M * r / R ^ 2) * (r / R) ^ n := hsn2.tsum_le_tsum hle2 hgeo2
      _ = (M * r / R ^ 2) * (1 - r / R)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg (le_of_lt hr_pos) (le_of_lt hR0))
            ((div_lt_one hR0).mpr hRr)]
      _ = M * r / (R * (R - r)) := by
          have hRne : R ≠ 0 := ne_of_gt hR0
          have hRrne : R - r ≠ 0 := by linarith
          field_simp [hRne, hRrne]
      _ ≤ 2 * M * r / R ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hR0 (by linarith)) (pow_pos hR0 2)]
          have hMr : 0 ≤ M * r := mul_nonneg hM0 (le_of_lt hr_pos)
          have hRdiff : R ≤ 2 * (R - r) := by linarith
          have hstep : R * R ≤ 2 * (R * (R - r)) := by nlinarith
          have hstep2 : (M * r) * (R * R) ≤ (M * r) * (2 * (R * (R - r))) :=
            mul_le_mul_of_nonneg_left hstep hMr
          nlinarith
  have hineq : a 0 / R ≤ 2 * M * r / R ^ 2 := by
    rw [← hnorm_lhs, htail_eq, norm_neg]
    exact htail_bound
  have hmul : a 0 * R ≤ 2 * M * r := by
    have h1 := (div_le_div_iff₀ hR0 (pow_pos hR0 2)).mp hineq
    nlinarith [hR0]
  have hmul2 : 2 * M * r + a 0 ≤ a 0 * R := by
    have := mul_le_mul_of_nonneg_left hR_big (le_of_lt (hpos 0))
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt (hpos 0)), mul_one] at this
    exact this
  linarith [hpos 0]

/-! ### Part A: Sparse Subexponential Binomial Multiplier -/

/-- Elementary lower bound `n ^ k ≤ k ^ k * C(n + k, k)` in `ℕ`. -/
lemma pow_le_pow_mul_choose (n k : ℕ) :
    n ^ k ≤ k ^ k * (n + k).choose k := by
  have h2 : n ^ k * n.factorial ≤ (n + k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, Nat.add_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have h1 : (n + k).choose k * k.factorial * n.factorial = (n + k).factorial := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
  have h3 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h4 : n ^ k * n.factorial ≤ (k ^ k * (n + k).choose k) * n.factorial := by
    calc n ^ k * n.factorial ≤ (n + k).factorial := h2
      _ = (n + k).choose k * k.factorial * n.factorial := h1.symm
      _ ≤ (n + k).choose k * k ^ k * n.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      _ = (k ^ k * (n + k).choose k) * n.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h4 (Nat.factorial_pos n)

lemma div_pow_le_choose_real (n k : ℕ) (hk : 0 < k) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ ((n + k).choose k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_pow, div_le_iff₀ (pow_pos hkpos k)]
  have h := pow_le_pow_mul_choose n k
  have hR : ((n ^ k : ℕ) : ℝ) ≤ ((k ^ k * (n + k).choose k : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at hR
  linarith

/-- Binomial upper bound `C(n + k, k) * δ ^ k ≤ (1 + δ) ^ (n + k)` for `δ ≥ 0`. -/
lemma choose_mul_pow_le_one_add_pow (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((n + k).choose k : ℝ) * δ ^ k ≤ (1 + δ) ^ (n + k) := by
  have hexp : (1 + δ) ^ (n + k) =
      ∑ j ∈ Finset.range (n + k + 1), δ ^ j * (1 : ℝ) ^ (n + k - j) * ((n + k).choose j : ℝ) := by
    rw [add_comm, add_pow]
  rw [hexp]
  have hmem : k ∈ Finset.range (n + k + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun j => δ ^ j * (1 : ℝ) ^ (n + k - j) * ((n + k).choose j : ℝ))
    (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hδ j) (pow_nonneg zero_le_one _))
      (Nat.cast_nonneg _)) hmem
  simpa [one_pow, mul_one, mul_comm] using hle

/-- Binomial upper bound `C(n + k, k) ≤ 2 ^ (n + k)`. -/
lemma choose_le_two_pow (n k : ℕ) :
    ((n + k).choose k : ℝ) ≤ (2 : ℝ) ^ (n + k) := by
  have h := choose_mul_pow_le_one_add_pow n k (δ := 1) zero_le_one
  norm_num at h
  exact h

/-- Recursive step choosing the next sparse index `n` and `k = n / (j + 1)^3`. -/
noncomputable def nextSparseStep (a : ℕ → ℝ) (hR₀ : 0 < singRadius a)
    (prevN prevK j : ℕ) : ℕ × ℕ :=
  let rj : ℝ := singRadius a * Real.exp (-(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3))
  have hrj_pos : 0 < rj := mul_pos hR₀ (Real.exp_pos _)
  have hrj_lt : rj < singRadius a := by
    have hneg : -(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3) < 0 := by
      have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) 3
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hexp : Real.exp (-(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3)) < 1 := Real.exp_lt_one_iff.mpr hneg
    calc rj = singRadius a * Real.exp (-(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3)) := rfl
      _ < singRadius a * 1 := mul_lt_mul_of_pos_left hexp hR₀
      _ = singRadius a := mul_one _
  let N : ℕ := max (prevN + 1) (2 * (j + 1) ^ 3 * (prevK + 2))
  let n : ℕ := Classical.choose (exists_large_dSeq_of_lt hrj_pos hrj_lt N 1)
  (n, n / (j + 1) ^ 3)

noncomputable def sparsePair (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 =>
    let p := sparsePair a hR₀ j
    nextSparseStep a hR₀ p.1 p.2 j

noncomputable def nSeq (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (j : ℕ) : ℕ :=
  (sparsePair a hR₀ j).1

noncomputable def kSeq (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (j : ℕ) : ℕ :=
  (sparsePair a hR₀ j).2

lemma sparsePair_spec (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (j : ℕ) :
    let n := nSeq a hR₀ (j + 1)
    let k := kSeq a hR₀ (j + 1)
    max (nSeq a hR₀ j + 1) (2 * (j + 1) ^ 3 * (kSeq a hR₀ j + 2)) ≤ n ∧
    k = n / (j + 1) ^ 3 ∧
    (singRadius a * Real.exp (-(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3))) ^ n < |dSeq a n| := by
  dsimp only [nSeq, kSeq, sparsePair, nextSparseStep]
  have hspec := Classical.choose_spec
    (exists_large_dSeq_of_lt (a := a)
      (r := singRadius a * Real.exp (-(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3)))
      (mul_pos hR₀ (Real.exp_pos _))
      (by
        have hneg : -(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3) < 0 :=
          div_neg_of_neg_of_pos (by linarith)
            (mul_pos (by linarith) (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) 3))
        have hexp : Real.exp (-(1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) ^ 3)) < 1 :=
          Real.exp_lt_one_iff.mpr hneg
        linarith [mul_lt_mul_of_pos_left hexp hR₀])
      (max ((sparsePair a hR₀ j).1 + 1) (2 * (j + 1) ^ 3 * ((sparsePair a hR₀ j).2 + 2))) 1)
  refine ⟨hspec.1, rfl, ?_⟩
  simpa [one_mul] using hspec.2

lemma kSeq_strictMono (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) :
    StrictMono (kSeq a hR₀) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h := sparsePair_spec a hR₀ j
  have h1 : 2 * (j + 1) ^ 3 * (kSeq a hR₀ j + 2) ≤ nSeq a hR₀ (j + 1) :=
    le_trans (le_max_right _ _) h.1
  have hpos : 0 < (j + 1) ^ 3 := pow_pos (Nat.succ_pos j) 3
  have hdiv : 2 * (kSeq a hR₀ j + 2) ≤ nSeq a hR₀ (j + 1) / (j + 1) ^ 3 := by
    rw [Nat.le_div_iff_mul_le hpos]
    calc 2 * (kSeq a hR₀ j + 2) * (j + 1) ^ 3 = 2 * (j + 1) ^ 3 * (kSeq a hR₀ j + 2) := by ring
      _ ≤ nSeq a hR₀ (j + 1) := h1
  rw [h.2.1]
  omega

lemma nSeq_strictMono (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) :
    StrictMono (nSeq a hR₀) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h := sparsePair_spec a hR₀ j
  have h1 : nSeq a hR₀ j + 1 ≤ nSeq a hR₀ (j + 1) := le_trans (le_max_left _ _) h.1
  omega

lemma kSeq_pos (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {j : ℕ} (hj : 1 ≤ j) :
    2 ≤ kSeq a hR₀ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := sparsePair_spec a hR₀ m
  have h1 : 2 * (m + 1) ^ 3 * (kSeq a hR₀ m + 2) ≤ nSeq a hR₀ (m + 1) :=
    le_trans (le_max_right _ _) h.1
  have hpos : 0 < (m + 1) ^ 3 := pow_pos (Nat.succ_pos m) 3
  have hdiv : 2 * (kSeq a hR₀ m + 2) ≤ nSeq a hR₀ (m + 1) / (m + 1) ^ 3 := by
    rw [Nat.le_div_iff_mul_le hpos]
    calc 2 * (kSeq a hR₀ m + 2) * (m + 1) ^ 3 = 2 * (m + 1) ^ 3 * (kSeq a hR₀ m + 2) := by ring
      _ ≤ nSeq a hR₀ (m + 1) := h1
  rw [h.2.1]
  omega

lemma nSeq_bounds (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {j : ℕ} (hj : 1 ≤ j) :
    j ^ 3 * kSeq a hR₀ j ≤ nSeq a hR₀ j ∧ nSeq a hR₀ j ≤ 2 * j ^ 3 * kSeq a hR₀ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := sparsePair_spec a hR₀ m
  have hk : kSeq a hR₀ (m + 1) = nSeq a hR₀ (m + 1) / (m + 1) ^ 3 := h.2.1
  have hk2 : 2 ≤ kSeq a hR₀ (m + 1) := kSeq_pos a hR₀ (by omega)
  have hpos : 0 < (m + 1) ^ 3 := pow_pos (Nat.succ_pos m) 3
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact Nat.mul_div_le (nSeq a hR₀ (m + 1)) ((m + 1) ^ 3)
  · have hmod := Nat.div_add_mod (nSeq a hR₀ (m + 1)) ((m + 1) ^ 3)
    have hlt : nSeq a hR₀ (m + 1) % (m + 1) ^ 3 < (m + 1) ^ 3 := Nat.mod_lt _ hpos
    rw [← hk] at hmod
    nlinarith

/-- Sparse weight sequence `β k`: `β 0 = 1`, `β (kSeq j) = j^{-2 kSeq j}` for `j ≥ 3`, else `0`. -/
noncomputable def βSeq (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else
    letI := Classical.dec (∃ j : ℕ, 3 ≤ j ∧ kSeq a hR₀ j = k)
    if h : ∃ j : ℕ, 3 ≤ j ∧ kSeq a hR₀ j = k then
      ((Classical.choose h : ℕ) : ℝ)⁻¹ ^ (2 * k)
    else 0

lemma βSeq_zero (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) : βSeq a hR₀ 0 = 1 := by
  simp [βSeq]

lemma βSeq_nonneg (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (k : ℕ) : 0 ≤ βSeq a hR₀ k := by
  unfold βSeq
  split_ifs with h0 h1
  · exact zero_le_one
  · exact pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  · exact le_rfl

lemma βSeq_at_kSeq (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {j : ℕ} (hj : 3 ≤ j) :
    βSeq a hR₀ (kSeq a hR₀ j) = ((j : ℝ)⁻¹) ^ (2 * kSeq a hR₀ j) := by
  have hkpos : kSeq a hR₀ j ≠ 0 := by
    have := kSeq_pos a hR₀ (by omega : 1 ≤ j); omega
  unfold βSeq
  have hex : ∃ i : ℕ, 3 ≤ i ∧ kSeq a hR₀ i = kSeq a hR₀ j := ⟨j, hj, rfl⟩
  simp only [hkpos, ite_false, hex, dite_true]
  have hchoose := (Classical.choose_spec hex).2
  have heq : Classical.choose hex = j := (kSeq_strictMono a hR₀).injective hchoose
  rw [heq]

lemma βSeq_superexp (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → βSeq a hR₀ k * B ^ k ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 3 (Real.sqrt (2 * B)))
  have hJ3 : 3 ≤ J := by
    have : (3 : ℝ) < (J : ℝ) := lt_of_le_of_lt (le_max_left _ _) hJ
    exact_mod_cast le_of_lt this
  have hJ2 : 2 * B ≤ (J : ℝ) ^ 2 := by
    have h1 : Real.sqrt (2 * B) ≤ (J : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hJ)
    have h2 : (Real.sqrt (2 * B)) ^ 2 ≤ (J : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  refine ⟨kSeq a hR₀ J + 1, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  unfold βSeq
  simp only [hk0, ite_false]
  split_ifs with hex
  · set j := Classical.choose hex
    have hj_spec := Classical.choose_spec hex
    have hkj_gt : kSeq a hR₀ J < kSeq a hR₀ j := by rw [hj_spec.2]; omega
    have hJj : J < j := (kSeq_strictMono a hR₀).lt_iff_lt.mp hkj_gt
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : (j : ℝ)⁻¹ ^ 2 * B ≤ 1 / 2 := by
      have hJle : (J : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_of_lt hJj)
      have hj2 : 2 * B ≤ (j : ℝ) ^ 2 :=
        le_trans hJ2 (pow_le_pow_left₀ (Nat.cast_nonneg J) hJle 2)
      rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hj_pos 2)]
      linarith
    have hrew : ((j : ℝ)⁻¹) ^ (2 * k) * B ^ k = ((j : ℝ)⁻¹ ^ 2 * B) ^ k := by
      rw [pow_mul, mul_pow]
    rw [hrew]
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt hj_pos)) 2) hB) hratio k
  · simp only [zero_mul]
    exact pow_nonneg (by norm_num) k

lemma summable_βSeq_mul_pow (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {B : ℝ} (hB : 0 ≤ B) :
    Summable (fun k : ℕ => βSeq a hR₀ k * B ^ k) := by
  rcases βSeq_superexp a hR₀ hB with ⟨K, hK⟩
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (summable_nat_add_iff K).mp ?_
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (βSeq_nonneg a hR₀ _) (pow_nonneg hB _))
    (fun k => hK (k + K) (Nat.le_add_left K k))
    ((summable_nat_add_iff K).mpr hgeo)

/-- The subexponential multiplier `Φ n = ∑' k, β k * C(n + k, k)`. -/
noncomputable def ΦSeq (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (n : ℕ) : ℝ :=
  ∑' k : ℕ, βSeq a hR₀ k * ((n + k).choose k : ℝ)

lemma summable_Φ_term (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (n : ℕ) :
    Summable (fun k : ℕ => βSeq a hR₀ k * ((n + k).choose k : ℝ)) := by
  have hdom : Summable (fun k : ℕ => (2 : ℝ) ^ n * (βSeq a hR₀ k * (2 : ℝ) ^ k)) :=
    (summable_βSeq_mul_pow a hR₀ (by norm_num : (0 : ℝ) ≤ 2)).mul_left ((2 : ℝ) ^ n)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (βSeq_nonneg a hR₀ k) (Nat.cast_nonneg _))
    (fun k => ?_) hdom
  calc βSeq a hR₀ k * ((n + k).choose k : ℝ)
      ≤ βSeq a hR₀ k * (2 : ℝ) ^ (n + k) :=
        mul_le_mul_of_nonneg_left (choose_le_two_pow n k) (βSeq_nonneg a hR₀ k)
    _ = (2 : ℝ) ^ n * (βSeq a hR₀ k * (2 : ℝ) ^ k) := by rw [pow_add]; ring

lemma one_le_ΦSeq (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (n : ℕ) :
    1 ≤ ΦSeq a hR₀ n := by
  unfold ΦSeq
  have h0 : (1 : ℝ) = βSeq a hR₀ 0 * ((n + 0).choose 0 : ℝ) := by
    simp [βSeq_zero]
  rw [h0]
  exact (summable_Φ_term a hR₀ n).le_tsum 0
    (fun k _ => mul_nonneg (βSeq_nonneg a hR₀ k) (Nat.cast_nonneg _))

lemma ΦSeq_subexp (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ΦSeq a hR₀ n ≤ M * (1 + δ) ^ n := by
  let B : ℝ := (1 + δ) / δ
  have hB : 0 ≤ B := div_nonneg (by linarith) (le_of_lt hδ)
  have hsumB := summable_βSeq_mul_pow a hR₀ hB
  refine ⟨∑' k : ℕ, βSeq a hR₀ k * B ^ k,
    tsum_nonneg (fun k => mul_nonneg (βSeq_nonneg a hR₀ k) (pow_nonneg hB k)), fun n => ?_⟩
  unfold ΦSeq
  rw [← tsum_mul_right]
  refine (summable_Φ_term a hR₀ n).tsum_le_tsum (fun k => ?_) (hsumB.mul_right _)
  have hch := choose_mul_pow_le_one_add_pow n k (le_of_lt hδ)
  have hdiv : ((n + k).choose k : ℝ) ≤ B ^ k * (1 + δ) ^ n := by
    rw [div_pow, mul_comm, ← mul_div_assoc, le_div_iff₀ (pow_pos hδ k)]
    rw [pow_add] at hch
    linarith
  calc βSeq a hR₀ k * ((n + k).choose k : ℝ)
      ≤ βSeq a hR₀ k * (B ^ k * (1 + δ) ^ n) :=
        mul_le_mul_of_nonneg_left hdiv (βSeq_nonneg a hR₀ k)
    _ = βSeq a hR₀ k * B ^ k * (1 + δ) ^ n := by ring

lemma ΦSeq_nonneg_diff (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (n : ℕ) :
    0 ≤ ΦSeq a hR₀ (n + 1) - ΦSeq a hR₀ n := by
  unfold ΦSeq
  rw [sub_nonneg]
  refine (summable_Φ_term a hR₀ n).tsum_le_tsum (fun k => ?_) (summable_Φ_term a hR₀ (n + 1))
  refine mul_le_mul_of_nonneg_left ?_ (βSeq_nonneg a hR₀ k)
  exact Nat.cast_le.mpr (Nat.choose_le_choose k (by omega))

/-- Slow variation: for any `ε > 0`, eventually `Φ(n+1) - Φ(n) ≤ 2 * ε * Φ(n+1)`. -/
lemma ΦSeq_slow_variation (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ΦSeq a hR₀ (n + 1) - ΦSeq a hR₀ n ≤ 2 * ε * ΦSeq a hR₀ (n + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 1 ≤ m := by
    have h0 : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos one_pos hε) hm
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h0)
  have hm_inv : (1 : ℝ) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  -- Choose K so that for k ≥ K, β k * (2^(2*m+1))^k ≤ (1/2)^k
  rcases βSeq_superexp a hR₀ (B := (2 : ℝ) ^ (2 * m + 1)) (pow_nonneg (by norm_num) _) with ⟨K, hK⟩
  -- Choose L so that 2 * (1/2)^L ≤ ε
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 2 * (1 / 2 : ℝ) ^ L ≤ ε := by
    have ht : Tendsto (fun L : ℕ => 2 * (1 / 2 : ℝ) ^ L) atTop (𝓝 (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
    rw [mul_zero] at ht
    rcases (Metric.tendsto_atTop.mp ht ε hε) with ⟨L, hL'⟩
    refine ⟨L, ?_⟩
    have h := hL' L le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) L))] at h
    exact le_of_lt h
  refine ⟨m * max K L + m, fun n hn => ?_⟩
  let f : ℕ → ℝ := fun k => βSeq a hR₀ k * (((n + 1 + k).choose k : ℝ) - ((n + k).choose k : ℝ))
  have hf_sum : Summable f :=
    ((summable_Φ_term a hR₀ (n + 1)).sub (summable_Φ_term a hR₀ n)).congr (fun k => by simp [f, mul_sub])
  have hdiff_eq : ΦSeq a hR₀ (n + 1) - ΦSeq a hR₀ n = ∑' k : ℕ, f k := by
    unfold ΦSeq
    rw [← (summable_Φ_term a hR₀ (n + 1)).tsum_sub (summable_Φ_term a hR₀ n)]
    congr 1; ext k; simp [f, mul_sub]
  rw [hdiff_eq]
  -- Split `∑' k, f k` at cutoff `M := (n + 1) / m`
  let M : ℕ := (n + 1) / m
  have hM_ge_K : K ≤ M := by
    dsimp only [M]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
    have h1 : K ≤ max K L := le_max_left K L
    nlinarith
  have hM_ge_L : L ≤ M := by
    dsimp only [M]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
    have h1 : L ≤ max K L := le_max_right K L
    nlinarith
  rw [← hf_sum.sum_add_tsum_nat_add M]
  -- Head bound: for k < M, f k ≤ ε * (β k * C(n + 1 + k, k))
  have hhead : ∑ k ∈ Finset.range M, f k ≤ ε * ΦSeq a hR₀ (n + 1) := by
    have hstep : ∀ k ∈ Finset.range M,
        f k ≤ ε * (βSeq a hR₀ k * ((n + 1 + k).choose k : ℝ)) := by
      intro k hk
      dsimp only [f]
      rcases k with _ | k'
      · simp [mul_nonneg (le_of_lt hε) (βSeq_nonneg a hR₀ 0)]
      · have hch_sub : ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ) - ((n + (k' + 1)).choose (k' + 1) : ℝ) =
            ((n + (k' + 1)).choose k' : ℝ) := by
          have hnat : (n + 1 + (k' + 1)).choose (k' + 1) =
              (n + (k' + 1)).choose k' + (n + (k' + 1)).choose (k' + 1) := by
            have hrew : n + 1 + (k' + 1) = (n + (k' + 1)) + 1 := by omega
            rw [hrew, Nat.choose_succ_succ]
          have hcast : ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ) =
              ((n + (k' + 1)).choose k' : ℝ) + ((n + (k' + 1)).choose (k' + 1) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hmul_ch : ((n + (k' + 1)).choose k' : ℝ) * ((n + 1 + (k' + 1) : ℕ) : ℝ) =
            ((k' + 1 : ℕ) : ℝ) * ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ) := by
          have hnat : (n + 1 + (k' + 1)) * (n + (k' + 1)).choose k' =
              (k' + 1) * (n + 1 + (k' + 1)).choose (k' + 1) := by
            have hrew : n + 1 + (k' + 1) = (n + (k' + 1)) + 1 := by omega
            rw [hrew, Nat.add_one_mul_choose_eq]
            ring
          have hcast : (((n + 1 + (k' + 1)) * (n + (k' + 1)).choose k' : ℕ) : ℝ) =
              (((k' + 1) * (n + 1 + (k' + 1)).choose (k' + 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hcast ⊢
          linarith
        have hklt : k' + 1 < M := Finset.mem_range.mp hk
        have hkm : (k' + 1) * m ≤ n + 1 := by
          have h1 : k' + 1 ≤ (n + 1) / m := le_of_lt hklt
          exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp h1
        have hratio : (((k' + 1 : ℕ) : ℝ)) ≤ ε * ((n + 1 + (k' + 1) : ℕ) : ℝ) := by
          have hkmR : ((k' + 1 : ℕ) : ℝ) * (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hkm
          have hle1 : ((k' + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (m : ℝ) :=
            (le_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr hkmR
          have hle2 : ((n + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ε * ((n + 1 : ℕ) : ℝ) := by
            rw [div_eq_mul_inv, mul_comm]
            have : (m : ℝ)⁻¹ ≤ ε := by simpa [one_div] using le_of_lt hm_inv
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
          have hle3 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + (k' + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 1 + (k' + 1))
          nlinarith
        have hch_le : ((n + (k' + 1)).choose k' : ℝ) ≤ ε * ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ) := by
          have hpos_d : (0 : ℝ) < ((n + 1 + (k' + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmul2 : ((n + (k' + 1)).choose k' : ℝ) * ((n + 1 + (k' + 1) : ℕ) : ℝ) ≤
              (ε * ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ)) * ((n + 1 + (k' + 1) : ℕ) : ℝ) := by
            rw [hmul_ch]
            have := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg ((n + 1 + (k' + 1)).choose (k' + 1)))
            linarith
          exact le_of_mul_le_mul_right hmul2 hpos_d
        rw [hch_sub]
        calc βSeq a hR₀ (k' + 1) * ((n + (k' + 1)).choose k' : ℝ)
            ≤ βSeq a hR₀ (k' + 1) * (ε * ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hch_le (βSeq_nonneg a hR₀ _)
          _ = ε * (βSeq a hR₀ (k' + 1) * ((n + 1 + (k' + 1)).choose (k' + 1) : ℝ)) := by ring
    calc ∑ k ∈ Finset.range M, f k
        ≤ ∑ k ∈ Finset.range M, ε * (βSeq a hR₀ k * ((n + 1 + k).choose k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = ε * ∑ k ∈ Finset.range M, βSeq a hR₀ k * ((n + 1 + k).choose k : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ε * ΦSeq a hR₀ (n + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε)
          exact (summable_Φ_term a hR₀ (n + 1)).sum_le_tsum (Finset.range M)
            (fun k _ => mul_nonneg (βSeq_nonneg a hR₀ k) (Nat.cast_nonneg _))
  -- Tail bound: for k ≥ M, f k ≤ (1/2)^k, so ∑'_{k ≥ M} f k ≤ 2 * (1/2)^M ≤ ε ≤ ε * Φ(n+1)
  have htail : ∑' i : ℕ, f (i + M) ≤ ε * ΦSeq a hR₀ (n + 1) := by
    have hgeo : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + M)) :=
      (summable_nat_add_iff M).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hle_i : ∀ i : ℕ, f (i + M) ≤ (1 / 2 : ℝ) ^ (i + M) := by
      intro i
      let k := i + M
      have hkM : M ≤ k := Nat.le_add_left M i
      have hkK : K ≤ k := le_trans hM_ge_K hkM
      have hnk : n + 1 + k ≤ (2 * m + 1) * k := by
        have hM_mul : n + 1 < (M + 1) * m := by
          dsimp only [M]
          have := Nat.div_add_mod (n + 1) m
          have := Nat.mod_lt (n + 1) (by omega : 0 < m)
          nlinarith
        have hM1 : 1 ≤ M := by
          dsimp only [M]
          rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
          omega
        have hM_le_2k : M + 1 ≤ 2 * k := by omega
        have hmul_le : (M + 1) * m ≤ (2 * k) * m := Nat.mul_le_mul_right m hM_le_2k
        nlinarith
      have hch_le : ((n + 1 + k).choose k : ℝ) - ((n + k).choose k : ℝ) ≤ ((2 : ℝ) ^ (2 * m + 1)) ^ k := by
        calc ((n + 1 + k).choose k : ℝ) - ((n + k).choose k : ℝ)
            ≤ ((n + 1 + k).choose k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ((n + k).choose k)]
          _ ≤ (2 : ℝ) ^ (n + 1 + k) := choose_le_two_pow (n + 1) k
          _ ≤ (2 : ℝ) ^ ((2 * m + 1) * k) := pow_le_pow_right₀ (by norm_num) hnk
          _ = ((2 : ℝ) ^ (2 * m + 1)) ^ k := by rw [pow_mul]
      calc f k = βSeq a hR₀ k * (((n + 1 + k).choose k : ℝ) - ((n + k).choose k : ℝ)) := rfl
        _ ≤ βSeq a hR₀ k * ((2 : ℝ) ^ (2 * m + 1)) ^ k :=
          mul_le_mul_of_nonneg_left hch_le (βSeq_nonneg a hR₀ k)
        _ ≤ (1 / 2 : ℝ) ^ k := hK k hkK
    have htsum_geo : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + M) = 2 * (1 / 2 : ℝ) ^ M := by
      have hrew : (fun i : ℕ => (1 / 2 : ℝ) ^ (i + M)) = fun i => (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ i := by
        ext i; rw [pow_add, mul_comm]
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    calc ∑' i : ℕ, f (i + M)
        ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + M) :=
          ((summable_nat_add_iff M).mpr hf_sum).tsum_le_tsum hle_i hgeo
      _ = 2 * (1 / 2 : ℝ) ^ M := htsum_geo
      _ ≤ 2 * (1 / 2 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM_ge_L) (by norm_num)
      _ ≤ ε := hL
      _ = ε * 1 := (mul_one ε).symm
      _ ≤ ε * ΦSeq a hR₀ (n + 1) := mul_le_mul_of_nonneg_left (one_le_ΦSeq a hR₀ (n + 1)) (le_of_lt hε)
  linarith

/-- Along the sparse sequence `nSeq j` (`j ≥ 3`), `Φ(n_j) * |d(n_j)| / R₀^{n_j} ≥ 1`. -/
lemma one_le_ΦSeq_mul_dSeq_div (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) {j : ℕ} (hj : 3 ≤ j) :
    1 ≤ ΦSeq a hR₀ (nSeq a hR₀ j) * |dSeq a (nSeq a hR₀ j)| / (singRadius a) ^ (nSeq a hR₀ j) := by
  let n := nSeq a hR₀ j
  let k := kSeq a hR₀ j
  have hj1 : 1 ≤ j := by omega
  have hk2 : 2 ≤ k := kSeq_pos a hR₀ hj1
  have hk_pos : 0 < k := by omega
  have hnb := nSeq_bounds a hR₀ hj1
  have hΦ_ge : (j : ℝ) ^ k ≤ ΦSeq a hR₀ n := by
    have hterm : βSeq a hR₀ k * ((n + k).choose k : ℝ) ≤ ΦSeq a hR₀ n :=
      (summable_Φ_term a hR₀ n).le_tsum k
        (fun i _ => mul_nonneg (βSeq_nonneg a hR₀ i) (Nat.cast_nonneg _))
    rw [βSeq_at_kSeq a hR₀ hj] at hterm
    have hch := div_pow_le_choose_real n k hk_pos
    have hnk_ge : (j : ℝ) ^ 3 ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk_pos)]
      exact_mod_cast hnb.1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (j : ℝ) ^ k
        = ((j : ℝ)⁻¹ ^ 2 * (j : ℝ) ^ 3) ^ k := by
          congr 1; field_simp [ne_of_gt hj_pos]
      _ = ((j : ℝ)⁻¹) ^ (2 * k) * ((j : ℝ) ^ 3) ^ k := by rw [mul_pow, ← pow_mul]
      _ ≤ ((j : ℝ)⁻¹) ^ (2 * k) * ((n : ℝ) / (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (le_of_lt hj_pos) 3) hnk_ge k)
            (pow_nonneg (inv_nonneg.mpr (le_of_lt hj_pos)) _)
      _ ≤ ((j : ℝ)⁻¹) ^ (2 * k) * ((n + k).choose k : ℝ) :=
          mul_le_mul_of_nonneg_left hch (pow_nonneg (inv_nonneg.mpr (le_of_lt hj_pos)) _)
      _ ≤ ΦSeq a hR₀ n := hterm
  -- Also `|dSeq a n| / R₀ ^ n ≥ exp(-n / (2 * j^3))`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have hsp := sparsePair_spec a hR₀ m
  have hd_gt : (singRadius a * Real.exp (-(1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3))) ^ n < |dSeq a n| := hsp.2.2
  have hd_div : Real.exp (-(n : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3)) ≤ |dSeq a n| / (singRadius a) ^ n := by
    rw [le_div_iff₀ (pow_pos hR₀ n)]
    have hexp_pow : (Real.exp (-(1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3))) ^ n =
        Real.exp (-(n : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3)) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [mul_pow, hexp_pow] at hd_gt
    linarith
  -- Compare `(m + 1)^k ≥ exp(k) ≥ exp(n / (2 * (m+1)^3))`
  have hexp_le_j : Real.exp 1 ≤ ((m + 1 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    linarith [Real.exp_one_lt_d9]
  have hexp_k_le : Real.exp (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by
    calc Real.exp (k : ℝ) = Real.exp ((k : ℝ) * 1) := by ring_nf
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp_le_j k
  have hge_exp : Real.exp ((n : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3)) ≤ Real.exp (k : ℝ) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) 3))]
    have hnb2 : (n : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (k : ℝ) := by exact_mod_cast hnb.2
    linarith
  have hprod : (1 : ℝ) ≤ ΦSeq a hR₀ n * (|dSeq a n| / (singRadius a) ^ n) := by
    calc (1 : ℝ) = Real.exp ((n : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3)) *
          Real.exp (-(n : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3)) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ ΦSeq a hR₀ n * (|dSeq a n| / (singRadius a) ^ n) :=
          mul_le_mul (le_trans hge_exp (le_trans hexp_k_le hΦ_ge)) hd_div
            (le_of_lt (Real.exp_pos _)) (le_trans zero_le_one (one_le_ΦSeq a hR₀ n))
  rwa [← mul_div_assoc] at hprod

/-! ### Part B: Explicit Analytic Continuation of `G̃(s)` and Uniform Bound on Arc 1 -/

/-- Weighted Laurent series `G̃_laur(s) = ∑' n, Φ n * dSeq a n / s^(n + 1)`. -/
noncomputable def GtildeLaur (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((ΦSeq a hR₀ n * dSeq a n : ℝ) : ℂ) / s ^ (n + 1)

/-- Explicit analytic continuation `G̃_ext(s) = ∑' k, ∑' j, β k * a j * C(j+k, k) * s^k / (s+1)^(j+k+1)`. -/
noncomputable def GtildeExt (a : ℕ → ℝ) (hR₀ : 0 < singRadius a) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ∑' j : ℕ,
    ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)

/-- Exact binomial product identity `C(j+k, k) * C(n+k, j+k) = C(n+k, k) * C(n, j)` for `j ≤ n`. -/
lemma choose_mul_choose_shift {j k n : ℕ} (_hjn : j ≤ n) :
    (j + k).choose k * (n + k).choose (j + k) = (n + k).choose k * n.choose j := by
  have h1 := Nat.choose_mul (n := n + k) (k := j + k) (s := k) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  linarith [h1]

/-- For fixed `k` and `1 + ρ < ‖s‖`, inner sum matches `∑' n, C(n+k, k) * dSeq a n / s^(n+1)`. -/
lemma inner_ext_eq_laur {a : ℕ → ℝ} {C ρ : ℝ} (hρ0 : 0 < ρ)
    (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j)
    (k : ℕ) {s : ℂ} (hs : 1 + ρ < ‖s‖) :
    (∑' j : ℕ, ((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) =
      ∑' n : ℕ, ((((n + k).choose k : ℝ) * dSeq a n : ℝ) : ℂ) / s ^ (n + 1) := by
  have hs_gt1 : 1 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs_gt1; linarith
  have hinv_lt : ‖s⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hs_gt1
  let F : ℕ → ℕ → ℂ := fun j n =>
    if j ≤ n then
      ((((n + k).choose k : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * a j : ℝ) : ℂ) / s ^ (n + 1)
    else 0
  have hrow : ∀ j : ℕ,
      HasSum (F j) (((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) := by
    intro j
    have hnb := hasSum_neg_binom_complex (j + k) hinv_lt
    have hmul := hnb.mul_left (((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) / s ^ (j + 1))
    have hval : ((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) / s ^ (j + 1) *
        ((1 + s⁻¹) ^ (j + k + 1))⁻¹ =
        ((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1) := by
      have h1 : s * (1 + s⁻¹) = s + 1 := by rw [mul_add, mul_one, mul_inv_cancel₀ hs0]
      have hs1 : s + 1 ≠ 0 := by
        intro h0
        have : ‖s‖ = 1 := by
          have : s = -1 := eq_neg_of_add_eq_zero_left h0
          simp [this]
        linarith
      have hpow_eq : s ^ (j + k + 1) * (1 + s⁻¹) ^ (j + k + 1) = (s + 1) ^ (j + k + 1) := by
        rw [← mul_pow, h1]
      have hsk : s ^ (j + k + 1) = s ^ (j + 1) * s ^ k := by
        rw [← pow_add]; congr 1; omega
      have hdiv : ((1 + s⁻¹) ^ (j + k + 1))⁻¹ = s ^ (j + 1) * s ^ k / (s + 1) ^ (j + k + 1) := by
        rw [eq_div_iff (pow_ne_zero _ hs1), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (by
          intro h0; apply hs1; rw [← h1, h0, mul_zero]))]
        rw [← hsk, mul_comm, hpow_eq]
      rw [hdiv]
      field_simp [pow_ne_zero (j + 1) hs0, pow_ne_zero (j + k + 1) hs1]
    rw [hval] at hmul
    rw [← hasSum_nat_add_iff' j]
    have hpref : ∑ i ∈ Finset.range j, F j i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : ¬ j ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [F, hilt]
    rw [hpref, sub_zero]
    refine hmul.congr_fun fun m => ?_
    simp only [F, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
    have hch := choose_mul_choose_shift (j := j) (k := k) (n := m + j) (Nat.le_add_left j m)
    have hchC : (((j + k).choose k : ℂ) * (((m + j + k).choose (j + k) : ℂ))) =
        (((m + j + k).choose k : ℂ) * ((m + j).choose j : ℂ)) := by exact_mod_cast hch
    have hpow : (-s⁻¹) ^ m = (-1 : ℂ) ^ m / s ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow, div_eq_mul_inv]
    have hrew_idx : m + (j + k) = m + j + k := by omega
    rw [hrew_idx, hpow]
    push_cast
    have hmul_eq : (((a j : ℂ) * ((j + k).choose k : ℂ)) / s ^ (j + 1)) *
        (((m + j + k).choose (j + k) : ℂ) * ((-1 : ℂ) ^ m / s ^ m)) =
        (((j + k).choose k : ℂ) * ((m + j + k).choose (j + k) : ℂ)) *
          ((a j : ℂ) * (-1 : ℂ) ^ m / (s ^ (j + 1) * s ^ m)) := by ring
    rw [hmul_eq, hchC, ← pow_add]
    have hpow_s : j + 1 + m = m + j + 1 := by omega
    rw [hpow_s]
    ring
  have hcol : ∀ n : ℕ, HasSum (fun j => F j n)
      (((((n + k).choose k : ℝ) * dSeq a n : ℝ) : ℂ) / s ^ (n + 1)) := by
    intro n
    have hfin : ∀ j ∉ Finset.range (n + 1), F j n = 0 := by
      intro j hj
      have hgt : ¬ j ≤ n := by rw [Finset.mem_range] at hj; omega
      simp [F, hgt]
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), F j n =
        ((((n + k).choose k : ℝ) * dSeq a n : ℝ) : ℂ) / s ^ (n + 1) := by
      unfold dSeq
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [F, hjle, ite_true]
      push_cast
      ring
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hfin
  have hnorm_uncurry : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖) := by
    have hcol_norm : ∀ n : ℕ,
        HasSum (fun j : ℕ => ‖F j n‖)
          (((n + k).choose k : ℝ) * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j) / ‖s‖ ^ (n + 1)) := by
      intro n
      have hfin : ∀ j ∉ Finset.range (n + 1), ‖F j n‖ = 0 := by
        intro j hj
        have hgt : ¬ j ≤ n := by rw [Finset.mem_range] at hj; omega
        simp [F, hgt]
      have hsum_eq : ∑ j ∈ Finset.range (n + 1), ‖F j n‖ =
          ((n + k).choose k : ℝ) * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j) / ‖s‖ ^ (n + 1) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [F, hjle, ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          Nat.abs_cast, abs_of_nonneg (hpos j)]
        ring
      exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hfin
    have houter : Summable (fun n : ℕ =>
        ((n + k).choose k : ℝ) * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j) / ‖s‖ ^ (n + 1)) := by
      have hratio_lt : (1 + ρ) / ‖s‖ < 1 := (div_lt_one (by linarith)).mpr hs
      have hnb_r := (hasSum_neg_binom_real k (div_nonneg (by linarith) (by linarith)) hratio_lt).summable.mul_left (C / ‖s‖)
      refine Summable.of_nonneg_of_le
        (fun n => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpos j)))
          (pow_nonneg (norm_nonneg s) _))
        (fun n => ?_) hnb_r
      have hnum : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j ≤ C * (1 + ρ) ^ n := by
        calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j
            ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (C * ρ ^ j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdecay j) (Nat.cast_nonneg _)
          _ = C * ∑ j ∈ Finset.range (n + 1), ρ ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
          _ = C * (1 + ρ) ^ n := by rw [← add_pow, add_comm]
      calc ((n + k).choose k : ℝ) * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j) / ‖s‖ ^ (n + 1)
          ≤ ((n + k).choose k : ℝ) * (C * (1 + ρ) ^ n) / ‖s‖ ^ (n + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _))
              (pow_nonneg (norm_nonneg s) _)
        _ = C / ‖s‖ * (((n + k).choose k : ℝ) * ((1 + ρ) / ‖s‖) ^ n) := by
            rw [pow_succ', div_pow]; ring
    have houter_tsum : Summable (fun n : ℕ => ∑' j : ℕ, ‖F j n‖) :=
      houter.congr fun n => (hcol_norm n).tsum_eq.symm
    have hprod_swap : Summable (fun p : ℕ × ℕ => ‖F p.2 p.1‖) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖F p.2 p.1‖)
        (fun _ => norm_nonneg _)).mpr ⟨fun n => (hcol_norm n).summable, houter_tsum⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  have hF_uncurry : Summable (Function.uncurry F) := Summable.of_norm hnorm_uncurry
  have h1 : (∑' j : ℕ, ((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) =
      ∑' j : ℕ, ∑' n : ℕ, F j n := by
    congr 1; ext j; exact (hrow j).tsum_eq.symm
  have h2 : (∑' n : ℕ, ((((n + k).choose k : ℝ) * dSeq a n : ℝ) : ℂ) / s ^ (n + 1)) =
      ∑' n : ℕ, ∑' j : ℕ, F j n := by
    congr 1; ext n; exact (hcol n).tsum_eq.symm
  rw [h1, h2]
  exact (Summable.tsum_comm' hF_uncurry (fun j => (hrow j).summable) (fun n => (hcol n).summable)).symm

/-- For `1 + ρ < ‖s‖`, `GtildeExt a hR₀ s = GtildeLaur a hR₀ s`. -/
lemma GtildeExt_eq_GtildeLaur_of_gt {a : ℕ → ℝ} (hR₀ : 0 < singRadius a) {C ρ : ℝ}
    (_hC : 0 < C) (hρ0 : 0 < ρ) (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j)
    {s : ℂ} (hs : 1 + ρ < ‖s‖) :
    GtildeExt a hR₀ s = GtildeLaur a hR₀ s := by
  let H : ℕ → ℕ → ℂ := fun k n =>
    ((βSeq a hR₀ k * ((n + k).choose k : ℝ) * dSeq a n : ℝ) : ℂ) / s ^ (n + 1)
  have hrow : ∀ k : ℕ,
      (∑' j : ℕ, ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) =
        ∑' n : ℕ, H k n := by
    intro k
    have hinner := inner_ext_eq_laur hρ0 hpos hdecay k hs
    have hmul := congrArg (fun z : ℂ => (βSeq a hR₀ k : ℂ) * z) hinner
    rw [← tsum_mul_left, ← tsum_mul_left] at hmul
    have h1 : (∑' j : ℕ, ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) =
        ∑' j : ℕ, (βSeq a hR₀ k : ℂ) * (((a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) := by
      congr 1; ext j; push_cast; ring
    have h2 : (∑' n : ℕ, H k n) =
        ∑' n : ℕ, (βSeq a hR₀ k : ℂ) * (((((n + k).choose k : ℝ) * dSeq a n : ℝ) : ℂ) / s ^ (n + 1)) := by
      congr 1; ext n; dsimp only [H]; push_cast; ring
    rw [h1, h2, hmul]
  have hnorm_uncurry : Summable (fun p : ℕ × ℕ => ‖H p.1 p.2‖) := by
    have hcol_sum : ∀ n : ℕ, Summable (fun k : ℕ => ‖H k n‖) := by
      intro n
      have h1 := (summable_Φ_term a hR₀ n).mul_right (|dSeq a n| / ‖s‖ ^ (n + 1))
      refine h1.congr fun k => ?_
      simp only [H, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_mul,
        abs_of_nonneg (βSeq_nonneg a hR₀ k), Nat.abs_cast]
      ring
    have hcol_tsum : ∀ n : ℕ, ∑' k : ℕ, ‖H k n‖ = ΦSeq a hR₀ n * |dSeq a n| / ‖s‖ ^ (n + 1) := by
      intro n
      have hrew : (fun k : ℕ => ‖H k n‖) =
          fun k => (βSeq a hR₀ k * ((n + k).choose k : ℝ)) * (|dSeq a n| / ‖s‖ ^ (n + 1)) := by
        ext k
        simp only [H, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_mul,
          abs_of_nonneg (βSeq_nonneg a hR₀ k), Nat.abs_cast]
        ring
      rw [hrew, tsum_mul_right, ← mul_div_assoc]; rfl
    have houter : Summable (fun n : ℕ => ΦSeq a hR₀ n * |dSeq a n| / ‖s‖ ^ (n + 1)) := by
      obtain ⟨δ, hδ0, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * (1 + ρ) < ‖s‖ :=
        ⟨(‖s‖ / (1 + ρ) - 1) / 2, by
          have : 1 < ‖s‖ / (1 + ρ) := (one_lt_div (by linarith)).mpr hs
          linarith, by
          have h1 : (1 + (‖s‖ / (1 + ρ) - 1) / 2) * (1 + ρ) = (1 + ρ + ‖s‖) / 2 := by
            have hne : 1 + ρ ≠ 0 := by linarith
            field_simp [hne]; ring
          linarith⟩
      rcases ΦSeq_subexp a hR₀ hδ0 with ⟨M, hM0, hM⟩
      have hgeo : Summable (fun n : ℕ => (M * C / ‖s‖) * ((1 + δ) * (1 + ρ) / ‖s‖) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          ((div_lt_one (by linarith)).mpr hδ_lt)).mul_left (M * C / ‖s‖)
      refine Summable.of_nonneg_of_le
        (fun n => div_nonneg (mul_nonneg (le_trans zero_le_one (one_le_ΦSeq a hR₀ n)) (abs_nonneg _))
          (pow_nonneg (norm_nonneg s) _))
        (fun n => ?_) hgeo
      have hd := abs_dSeq_le hpos hdecay n
      calc ΦSeq a hR₀ n * |dSeq a n| / ‖s‖ ^ (n + 1)
          ≤ (M * (1 + δ) ^ n) * (C * (1 + ρ) ^ n) / ‖s‖ ^ (n + 1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (hM n) hd (abs_nonneg _) (mul_nonneg hM0 (pow_nonneg (by linarith) n)))
              (pow_nonneg (norm_nonneg s) _)
        _ = (M * C / ‖s‖) * ((1 + δ) * (1 + ρ) / ‖s‖) ^ n := by
            rw [pow_succ', div_pow, mul_pow]; ring
    have houter_tsum : Summable (fun n : ℕ => ∑' k : ℕ, ‖H k n‖) :=
      houter.congr fun n => (hcol_tsum n).symm
    have hprod_swap : Summable (fun p : ℕ × ℕ => ‖H p.2 p.1‖) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖H p.2 p.1‖)
        (fun _ => norm_nonneg _)).mpr ⟨hcol_sum, houter_tsum⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  have hH_uncurry : Summable (Function.uncurry H) := Summable.of_norm hnorm_uncurry
  have hrow_sum : ∀ k : ℕ, Summable (H k) := fun k =>
    Summable.of_norm (((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖H p.1 p.2‖)
      (fun _ => norm_nonneg _)).mp hnorm_uncurry).1 k)
  have hcol_sumC : ∀ n : ℕ, Summable (fun k => H k n) := fun n =>
    Summable.of_norm (by
      have hswap : Summable (fun p : ℕ × ℕ => ‖H p.2 p.1‖) :=
        (Equiv.prodComm ℕ ℕ).summable_iff.mpr hnorm_uncurry
      exact ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖H p.2 p.1‖)
        (fun _ => norm_nonneg _)).mp hswap).1 n)
  have hcol_eq : ∀ n : ℕ, ∑' k : ℕ, H k n = ((ΦSeq a hR₀ n * dSeq a n : ℝ) : ℂ) / s ^ (n + 1) := by
    intro n
    have hrew : (fun k : ℕ => H k n) =
        fun k => ((βSeq a hR₀ k * ((n + k).choose k : ℝ) : ℝ) : ℂ) * ((dSeq a n : ℂ) / s ^ (n + 1)) := by
      ext k; simp only [H]; push_cast; ring
    rw [hrew, tsum_mul_right, ← Complex.ofReal_tsum]
    unfold ΦSeq
    push_cast; ring
  unfold GtildeExt GtildeLaur
  have h1 : (∑' k : ℕ, ∑' j : ℕ,
      ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)) =
      ∑' k : ℕ, ∑' n : ℕ, H k n := by
    congr 1; ext k; exact hrow k
  rw [h1, ← Summable.tsum_comm' hH_uncurry hrow_sum hcol_sumC]
  congr 1; ext n; exact hcol_eq n

/-- `GtildeLaur` is holomorphic on `{s | singRadius a < ‖s‖}`. -/
lemma differentiableOn_GtildeLaur {a : ℕ → ℝ} (hR₀ : 0 < singRadius a) {C ρ : ℝ}
    (hρ0 : 0 < ρ) (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j) :
    DifferentiableOn ℂ (GtildeLaur a hR₀) {s : ℂ | singRadius a < ‖s‖} := by
  intro s hs
  have hs' : singRadius a < ‖s‖ := hs
  obtain ⟨r₁, hR_lt, hr₁_lt⟩ : ∃ r₁ : ℝ, singRadius a < r₁ ∧ r₁ < ‖s‖ :=
    ⟨(singRadius a + ‖s‖) / 2, by linarith, by linarith⟩
  have hr₁_pos : 0 < r₁ := lt_trans hR₀ hR_lt
  obtain ⟨r₂, hr₁_lt2, hr₂_lt⟩ : ∃ r₂ : ℝ, r₁ < r₂ ∧ r₂ < ‖s‖ :=
    ⟨(r₁ + ‖s‖) / 2, by linarith, by linarith⟩
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hr₁_lt2
  let δ : ℝ := r₂ / r₁ - 1
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    have : 1 < r₂ / r₁ := (one_lt_div hr₁_pos).mpr hr₁_lt2
    linarith
  rcases exists_growth_bound_of_gt hρ0 hpos hdecay hR_lt with ⟨M₁, hM₁0, hM₁⟩
  rcases ΦSeq_subexp a hR₀ hδ0 with ⟨M₂, hM₂0, hM₂⟩
  have hbound : ∀ n : ℕ, |ΦSeq a hR₀ n * dSeq a n| ≤ (M₂ * M₁) * r₂ ^ n := by
    intro n
    rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (one_le_ΦSeq a hR₀ n))]
    have h1δ : (1 + δ) * r₁ = r₂ := by
      dsimp only [δ]
      have hne : r₁ ≠ 0 := ne_of_gt hr₁_pos
      field_simp [hne]; ring
    calc ΦSeq a hR₀ n * |dSeq a n|
        ≤ (M₂ * (1 + δ) ^ n) * (M₁ * r₁ ^ n) :=
          mul_le_mul (hM₂ n) (hM₁ n) (abs_nonneg _) (mul_nonneg hM₂0 (pow_nonneg (by linarith) n))
      _ = (M₂ * M₁) * ((1 + δ) * r₁) ^ n := by rw [mul_pow]; ring
      _ = (M₂ * M₁) * r₂ ^ n := by rw [h1δ]
  have hdiff := differentiableOn_Glaur (c := fun n => ΦSeq a hR₀ n * dSeq a n)
    (mul_nonneg hM₂0 hM₁0) hr₂_pos hbound
  have hopen : IsOpen {w : ℂ | r₂ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  exact (hdiff.differentiableAt (hopen.mem_nhds hr₂_lt)).differentiableWithinAt

/-- Inner bound on the `k`-th sum of `GtildeExt` when `ρ' ≤ ‖s + 1‖` and `‖s‖ ≤ B`. -/
lemma norm_GtildeExt_inner_le {a : ℕ → ℝ} (hR₀ : 0 < singRadius a) {C ρ ρ' B : ℝ}
    (hC : 0 < C) (hρ0 : 0 < ρ) (hρlt : ρ < ρ') (hB0 : 0 ≤ B)
    (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j)
    {s : ℂ} (hs1 : ρ' ≤ ‖s + 1‖) (hsB : ‖s‖ ≤ B) (k : ℕ) :
    ‖∑' j : ℕ, ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖ ≤
      βSeq a hR₀ k * B ^ k * (C / (ρ' - ρ) ^ (k + 1)) := by
  have hρ'_pos : 0 < ρ' := lt_trans hρ0 hρlt
  have hratio_lt : ρ / ρ' < 1 := (div_lt_one hρ'_pos).mpr hρlt
  have hβ0 : 0 ≤ βSeq a hR₀ k := βSeq_nonneg a hR₀ k
  have hnb := hasSum_neg_binom_real k (div_nonneg (le_of_lt hρ0) (le_of_lt hρ'_pos)) hratio_lt
  have hdom := hnb.summable.mul_left (βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1)))
  have hterm_le : ∀ j : ℕ,
      ‖((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖ ≤
        (βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1))) * (((j + k).choose k : ℝ) * (ρ / ρ') ^ j) := by
    intro j
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow,
      abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (hpos j), Nat.abs_cast]
    have hnum : βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) * ‖s‖ ^ k ≤
        βSeq a hR₀ k * (C * ρ ^ j) * ((j + k).choose k : ℝ) * B ^ k := by
      refine mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdecay j) hβ0)
          (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg s) hsB k) (pow_nonneg (norm_nonneg s) k)
        (mul_nonneg (mul_nonneg hβ0 (mul_nonneg (le_of_lt hC) (pow_nonneg (le_of_lt hρ0) j)))
          (Nat.cast_nonneg _))
    calc βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) * ‖s‖ ^ k / ‖s + 1‖ ^ (j + k + 1)
        ≤ (βSeq a hR₀ k * (C * ρ ^ j) * ((j + k).choose k : ℝ) * B ^ k) / ρ' ^ (j + k + 1) :=
          div_le_div₀ (by positivity) hnum (pow_pos hρ'_pos _)
            (pow_le_pow_left₀ (le_of_lt hρ'_pos) hs1 _)
      _ = (βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1))) * (((j + k).choose k : ℝ) * (ρ / ρ') ^ j) := by
          have hpow : ρ' ^ (j + k + 1) = ρ' ^ j * ρ' ^ (k + 1) := by
            rw [Nat.add_assoc, pow_add]
          rw [hpow, div_pow]
          ring
  have hsn : Summable (fun j : ℕ =>
      ‖((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom
  calc ‖∑' j : ℕ, ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖
      ≤ ∑' j : ℕ, ‖((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j : ℕ, (βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1))) * (((j + k).choose k : ℝ) * (ρ / ρ') ^ j) :=
        hsn.tsum_le_tsum hterm_le hdom
    _ = βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1)) * ((1 - ρ / ρ') ^ (k + 1))⁻¹ := by
        rw [tsum_mul_left, hnb.tsum_eq]
    _ = βSeq a hR₀ k * B ^ k * (C / (ρ' - ρ) ^ (k + 1)) := by
        have h1 : ρ' * (1 - ρ / ρ') = ρ' - ρ := by
          have hne : ρ' ≠ 0 := ne_of_gt hρ'_pos
          field_simp [hne]
        have h2 : ρ' ^ (k + 1) * (1 - ρ / ρ') ^ (k + 1) = (ρ' - ρ) ^ (k + 1) := by
          rw [← mul_pow, h1]
        have h3 : (C / ρ' ^ (k + 1)) * ((1 - ρ / ρ') ^ (k + 1))⁻¹ = C / (ρ' - ρ) ^ (k + 1) := by
          rw [div_eq_mul_inv, mul_assoc, ← mul_inv, h2, ← div_eq_mul_inv]
        rw [mul_assoc, h3]

/-- Bound on `GtildeExt` when `ρ' ≤ ‖s + 1‖` and `‖s‖ ≤ B`. -/
lemma norm_GtildeExt_le {a : ℕ → ℝ} (hR₀ : 0 < singRadius a) {C ρ ρ' B : ℝ}
    (hC : 0 < C) (hρ0 : 0 < ρ) (hρlt : ρ < ρ') (hB0 : 0 ≤ B)
    (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j)
    {s : ℂ} (hs1 : ρ' ≤ ‖s + 1‖) (hsB : ‖s‖ ≤ B) :
    ‖GtildeExt a hR₀ s‖ ≤
      ∑' k : ℕ, βSeq a hR₀ k * B ^ k * (C / (ρ' - ρ) ^ (k + 1)) := by
  have hinner_le : ∀ k : ℕ,
      ‖∑' j : ℕ, ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖ ≤
        βSeq a hR₀ k * B ^ k * (C / (ρ' - ρ) ^ (k + 1)) :=
    norm_GtildeExt_inner_le hR₀ hC hρ0 hρlt hB0 hpos hdecay hs1 hsB
  have houter_dom : Summable (fun k : ℕ => βSeq a hR₀ k * B ^ k * (C / (ρ' - ρ) ^ (k + 1))) := by
    have hsum := (summable_βSeq_mul_pow a hR₀ (B := B / (ρ' - ρ))
      (div_nonneg hB0 (by linarith))).mul_right (C / (ρ' - ρ))
    refine hsum.congr fun k => ?_
    rw [div_pow, pow_succ', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hsn_outer : Summable (fun k : ℕ =>
      ‖∑' j : ℕ, ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * s ^ k / (s + 1) ^ (j + k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hinner_le houter_dom
  unfold GtildeExt
  exact le_trans (norm_tsum_le_tsum_norm hsn_outer) (hsn_outer.tsum_le_tsum hinner_le houter_dom)

/-- `GtildeExt` is holomorphic on `{s | ρ < ‖s + 1‖}`. -/
lemma differentiableOn_GtildeExt {a : ℕ → ℝ} (hR₀ : 0 < singRadius a) {C ρ : ℝ}
    (hC : 0 < C) (hρ0 : 0 < ρ) (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j) :
    DifferentiableOn ℂ (GtildeExt a hR₀) {s : ℂ | ρ < ‖s + 1‖} := by
  intro s hs
  have hs' : ρ < ‖s + 1‖ := hs
  obtain ⟨ρ', hρlt, hρ'_lt⟩ : ∃ ρ' : ℝ, ρ < ρ' ∧ ρ' < ‖s + 1‖ :=
    ⟨(ρ + ‖s + 1‖) / 2, by linarith, by linarith⟩
  have hρ'_pos : 0 < ρ' := lt_trans hρ0 hρlt
  let B : ℝ := ‖s‖ + 1
  have hB0 : 0 ≤ B := by positivity
  set U : Set ℂ := {w : ℂ | ρ' < ‖w + 1‖ ∧ ‖w‖ < B}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨hρ'_lt, by dsimp only [B]; linarith⟩
  have houter_dom : Summable (fun k : ℕ => βSeq a hR₀ k * B ^ k * (C / (ρ' - ρ) ^ (k + 1))) := by
    have hsum := (summable_βSeq_mul_pow a hR₀ (B := B / (ρ' - ρ))
      (div_nonneg hB0 (by linarith))).mul_right (C / (ρ' - ρ))
    refine hsum.congr fun k => ?_
    rw [div_pow, pow_succ', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hdiffU : DifferentiableOn ℂ (GtildeExt a hR₀) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm houter_dom (fun k => ?_) hU_open (fun k w hw => ?_)
    · -- Inner sum for fixed `k` is differentiable on `U`
      have hβ0 : 0 ≤ βSeq a hR₀ k := βSeq_nonneg a hR₀ k
      have hnb := hasSum_neg_binom_real k (div_nonneg (le_of_lt hρ0) (le_of_lt hρ'_pos))
        ((div_lt_one hρ'_pos).mpr hρlt)
      refine Complex.differentiableOn_tsum_of_summable_norm
        (hnb.summable.mul_left (βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1))))
        (fun j w hw => ?_) hU_open (fun j w hw => ?_)
      · have hw0 : w + 1 ≠ 0 := by intro h0; have := hw.1; simp [h0] at this; linarith
        have h1 : DifferentiableAt ℂ
            (fun z : ℂ => ((βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) : ℝ) : ℂ) * z ^ k) w :=
          (differentiableAt_const _).mul (differentiableAt_id.pow k)
        have h2 : DifferentiableAt ℂ (fun z : ℂ => (z + 1) ^ (j + k + 1)) w :=
          (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).pow (j + k + 1)
        exact (h1.div h2 (pow_ne_zero _ hw0)).differentiableWithinAt
      · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow,
          abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (hpos j), Nat.abs_cast]
        have hnum : βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) * ‖w‖ ^ k ≤
            βSeq a hR₀ k * (C * ρ ^ j) * ((j + k).choose k : ℝ) * B ^ k :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdecay j) hβ0)
              (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw.2) k) (pow_nonneg (norm_nonneg w) k)
            (mul_nonneg (mul_nonneg hβ0
              (mul_nonneg (le_of_lt hC) (pow_nonneg (le_of_lt hρ0) j))) (Nat.cast_nonneg _))
        calc βSeq a hR₀ k * a j * ((j + k).choose k : ℝ) * ‖w‖ ^ k / ‖w + 1‖ ^ (j + k + 1)
            ≤ (βSeq a hR₀ k * (C * ρ ^ j) * ((j + k).choose k : ℝ) * B ^ k) / ρ' ^ (j + k + 1) :=
              div_le_div₀ (by positivity) hnum (pow_pos hρ'_pos _)
                (pow_le_pow_left₀ (le_of_lt hρ'_pos) (le_of_lt hw.1) _)
          _ = (βSeq a hR₀ k * B ^ k * (C / ρ' ^ (k + 1))) * (((j + k).choose k : ℝ) * (ρ / ρ') ^ j) := by
              have hpow : ρ' ^ (j + k + 1) = ρ' ^ j * ρ' ^ (k + 1) := by
                rw [Nat.add_assoc, pow_add]
              rw [hpow, div_pow]; ring
    · exact norm_GtildeExt_inner_le hR₀ hC hρ0 hρlt hB0 hpos hdecay (le_of_lt hw.1) (le_of_lt hw.2) k
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hsU)).differentiableWithinAt

/-- Identity theorem: `GtildeLaur = GtildeExt` on all of `{s | singRadius a < ‖s‖ ∧ ρ < ‖s + 1‖}`. -/
lemma GtildeLaur_eq_GtildeExt {a : ℕ → ℝ} (hR₀ : 0 < singRadius a) {C ρ : ℝ}
    (hC : 0 < C) (hρ0 : 0 < ρ) (hpos : ∀ j, 0 ≤ a j) (hdecay : ∀ j, a j ≤ C * ρ ^ j) :
    Set.EqOn (GtildeLaur a hR₀) (GtildeExt a hR₀) {s : ℂ | singRadius a < ‖s‖ ∧ ρ < ‖s + 1‖} := by
  set Ω : Set ℂ := {s : ℂ | singRadius a < ‖s‖ ∧ ρ < ‖s + 1‖}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))
  have hΩ_pre : IsPreconnected Ω := isPreconnected_compl_two_closedBalls (singRadius a) ρ
  have hAnL : AnalyticOnNhd ℂ (GtildeLaur a hR₀) Ω :=
    ((differentiableOn_GtildeLaur hR₀ hρ0 hpos hdecay).mono (fun _ h => h.1)).analyticOnNhd hΩ_open
  have hAnE : AnalyticOnNhd ℂ (GtildeExt a hR₀) Ω :=
    ((differentiableOn_GtildeExt hR₀ hC hρ0 hpos hdecay).mono (fun _ h => h.2)).analyticOnNhd hΩ_open
  have hR_le : singRadius a ≤ 1 + ρ := singRadius_le hρ0 hpos hdecay
  let z₀ : ℂ := ((2 + ρ : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = 2 + ρ := by
    change ‖((2 + ρ : ℝ) : ℂ)‖ = 2 + ρ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hz₀_mem : z₀ ∈ Ω := by
    refine ⟨by linarith, ?_⟩
    have h1 : ‖z₀ + 1‖ = 3 + ρ := by
      have : z₀ + 1 = ((3 + ρ : ℝ) : ℂ) := by
        change ((2 + ρ : ℝ) : ℂ) + 1 = ((3 + ρ : ℝ) : ℂ)
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hev : GtildeLaur a hR₀ =ᶠ[𝓝 z₀] GtildeExt a hR₀ := by
    have hopen : IsOpen {s : ℂ | 1 + ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
    have hz₀_big : z₀ ∈ {s : ℂ | 1 + ρ < ‖s‖} := by show 1 + ρ < ‖z₀‖; linarith
    exact Filter.eventually_of_mem (hopen.mem_nhds hz₀_big)
      (fun s hs => (GtildeExt_eq_GtildeLaur_of_gt hR₀ hC hρ0 hpos hdecay hs).symm)
  exact hAnL.eqOn_of_preconnected_of_eventuallyEq hAnE hΩ_pre hz₀_mem hev

/-! ### Part C: Elementary Parseval on `[0, 2π]` and Final Contradiction -/

/-- Normalized `L²` energy on `[0, 2π]`. -/
noncomputable def circleL2 (f : ℝ → ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2

lemma circleL2_nonneg (f : ℝ → ℂ) : 0 ≤ circleL2 f := by
  unfold circleL2
  refine mul_nonneg (div_nonneg zero_le_one (by linarith [Real.pi_pos])) ?_
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => sq_nonneg _)

/-- Elementary orthogonality of negative Fourier modes on `[0, 2π]`. -/
lemma integral_fourier_ortho (m n : ℕ) :
    (1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((m + 1 : ℕ) : ℂ) * I * (θ : ℂ)) *
        Complex.exp (((n + 1 : ℕ) : ℂ) * I * (θ : ℂ))) =
      if m = n then (1 : ℂ) else 0 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi
  by_cases hmn : m = n
  · subst hmn
    simp only [ite_true]
    have h1 : ∀ θ : ℝ,
        Complex.exp (-((m + 1 : ℕ) : ℂ) * I * (θ : ℂ)) *
        Complex.exp (((m + 1 : ℕ) : ℂ) * I * (θ : ℂ)) = 1 := fun θ => by
      rw [← Complex.exp_add]
      have : -((m + 1 : ℕ) : ℂ) * I * (θ : ℂ) + ((m + 1 : ℕ) : ℂ) * I * (θ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    simp only [h1, intervalIntegral.integral_const, sub_zero, mul_one,
      Complex.real_smul]
    push_cast
    field_simp [hpiC]
  · simp only [hmn, ite_false]
    let d : ℤ := (n : ℤ) - (m : ℤ)
    have hd0 : d ≠ 0 := by dsimp only [d]; omega
    have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    have hc0 : (d : ℂ) * I ≠ 0 := mul_ne_zero hdC Complex.I_ne_zero
    have hfun : ∀ θ : ℝ,
        Complex.exp (-((m + 1 : ℕ) : ℂ) * I * (θ : ℂ)) *
        Complex.exp (((n + 1 : ℕ) : ℂ) * I * (θ : ℂ)) =
        Complex.exp ((d : ℂ) * I * (θ : ℂ)) := fun θ => by
      rw [← Complex.exp_add]
      congr 1
      simp only [d, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      ring
    simp only [hfun]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp ((d : ℂ) * I * (t : ℂ)) / ((d : ℂ) * I))
          (Complex.exp ((d : ℂ) * I * (θ : ℂ))) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => (d : ℂ) * I * (t : ℂ)) ((d : ℂ) * I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((d : ℂ) * I)
      have h2 := (h1.cexp).div_const ((d : ℂ) * I)
      rwa [mul_div_cancel_right₀ _ hc0] at h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp ((d : ℂ) * I * (t : ℂ))) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((d : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hrew : (d : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ) = (d : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [hrew]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [h2pi]
    simp

/-- Square-summability of `c n ^ 2 / r ^ (2*n + 2)` from absolute summability of `|c n| / r ^ (n + 1)`. -/
lemma summable_sq_div_of_summable_abs_div {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ => |c n| / r ^ (n + 1))) :
    Summable (fun n : ℕ => (c n) ^ 2 / r ^ (2 * n + 2)) := by
  let S : ℝ := ∑' k : ℕ, |c k| / r ^ (k + 1)
  refine Summable.of_nonneg_of_le
    (fun n => div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hr) _))
    (fun n => ?_) (hsum.mul_left S)
  have hle : |c n| / r ^ (n + 1) ≤ S :=
    hsum.le_tsum n (fun k _ => div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr) _))
  have hpow : (r ^ (n + 1)) ^ 2 = r ^ (2 * n + 2) := by
    rw [← pow_mul]; congr 1; omega
  have heq : (c n) ^ 2 / r ^ (2 * n + 2) = (|c n| / r ^ (n + 1)) * (|c n| / r ^ (n + 1)) := by
    rw [div_mul_div_comm, ← sq, ← sq, sq_abs, hpow]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hle (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr) _))

/-- Diagonal sum on `ℕ × ℕ` matches the 1D sum on `ℕ`. -/
lemma hasSum_diag_prod {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) :
    HasSum (fun p : ℕ × ℕ => if p.1 = p.2 then f p.1 else 0) S := by
  have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun _ _ h => (Prod.mk.inj h).1
  have hrange : ∀ p : ℕ × ℕ, p ∉ Set.range (fun n : ℕ => (n, n)) →
      (if p.1 = p.2 then f p.1 else 0) = 0 := by
    intro p hp
    have hne : p.1 ≠ p.2 := fun h => hp ⟨p.1, Prod.ext rfl h⟩
    simp [hne]
  refine (hinj.hasSum_iff hrange).mp ?_
  refine hf.congr_fun fun n => ?_
  simp

/-- Pointwise norm-squared expansion of a Laurent series into a double sum over `ℕ × ℕ`. -/
lemma norm_sq_tsum_eq_tsum_prod {u : ℕ → ℂ} (hu : Summable (fun n : ℕ => ‖u n‖)) :
    ((‖∑' n : ℕ, u n‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, u p.1 * starRingEnd ℂ (u p.2) := by
  have hsq : ((‖∑' n : ℕ, u n‖ ^ 2 : ℝ) : ℂ) =
      (∑' n : ℕ, u n) * starRingEnd ℂ (∑' n : ℕ, u n) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj_tsum : starRingEnd ℂ (∑' n : ℕ, u n) = ∑' n : ℕ, starRingEnd ℂ (u n) :=
    Complex.conjCLE.map_tsum
  have hstar : Summable (fun n : ℕ => ‖starRingEnd ℂ (u n)‖) := by
    simpa [Complex.norm_conj] using hu
  rw [hsq, hconj_tsum]
  exact tsum_mul_tsum_of_summable_norm hu hstar

/-- Single Fourier mode of a Laurent series on `‖s‖ = r`. -/
noncomputable def fourierMode (c : ℕ → ℝ) (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ((c n / r ^ (n + 1) : ℝ) : ℂ) * Complex.exp (-((n + 1 : ℕ) : ℂ) * I * (θ : ℂ))

lemma laurent_term_eq_fourierMode (c : ℕ → ℝ) (r : ℝ) (n : ℕ) (θ : ℝ) :
    (c n : ℂ) / ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (n + 1) = fourierMode c r n θ := by
  unfold fourierMode
  rw [mul_pow, ← Complex.exp_nat_mul, div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
  have h1 : -(((n + 1 : ℕ) : ℂ) * (I * (θ : ℂ))) = -((n + 1 : ℕ) : ℂ) * I * (θ : ℂ) := by ring
  rw [h1, Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv]
  ring

lemma norm_fourierMode {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (n : ℕ) (θ : ℝ) :
    ‖fourierMode c r n θ‖ = |c n| / r ^ (n + 1) := by
  unfold fourierMode
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr (n + 1))]
  have hexp1 : ‖Complex.exp (-((n + 1 : ℕ) : ℂ) * I * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-((n + 1 : ℕ) : ℂ) * I * (θ : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre, Real.exp_zero]
  rw [hexp1, mul_one]

lemma fourierMode_mul_conj_eq (c : ℕ → ℝ) (r : ℝ) (m n : ℕ) (θ : ℝ) :
    fourierMode c r m θ * starRingEnd ℂ (fourierMode c r n θ) =
      (((c m / r ^ (m + 1)) * (c n / r ^ (n + 1)) : ℝ) : ℂ) *
        (Complex.exp (-((m + 1 : ℕ) : ℂ) * I * (θ : ℂ)) *
         Complex.exp (((n + 1 : ℕ) : ℂ) * I * (θ : ℂ))) := by
  unfold fourierMode
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-((n + 1 : ℕ) : ℂ) * I * (θ : ℂ)) =
      ((n + 1 : ℕ) : ℂ) * I * (θ : ℂ) := by
    simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj, Complex.ofReal_mul]
  ring

lemma continuous_fourierMode_mul_conj (c : ℕ → ℝ) (r : ℝ) (m n : ℕ) :
    Continuous (fun θ : ℝ => fourierMode c r m θ * starRingEnd ℂ (fourierMode c r n θ)) := by
  have hfun : (fun θ : ℝ => fourierMode c r m θ * starRingEnd ℂ (fourierMode c r n θ)) =
      fun θ : ℝ => (((c m / r ^ (m + 1)) * (c n / r ^ (n + 1)) : ℝ) : ℂ) *
        (Complex.exp (-((m + 1 : ℕ) : ℂ) * I * (θ : ℂ)) *
         Complex.exp (((n + 1 : ℕ) : ℂ) * I * (θ : ℂ))) := funext (fourierMode_mul_conj_eq c r m n)
  rw [hfun]
  have h1 : Continuous (fun θ : ℝ => Complex.exp (-((m + 1 : ℕ) : ℂ) * I * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have h2 : Continuous (fun θ : ℝ => Complex.exp (((n + 1 : ℕ) : ℂ) * I * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact continuous_const.mul (h1.mul h2)

lemma integral_fourierMode_mul_conj (c : ℕ → ℝ) (r : ℝ) (m n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fourierMode c r m θ * starRingEnd ℂ (fourierMode c r n θ) =
      if m = n then (((c m) ^ 2 / r ^ (2 * m + 2) : ℝ) : ℂ) else 0 := by
  simp only [fourierMode_mul_conj_eq, intervalIntegral.integral_const_mul]
  rw [mul_left_comm]
  have hortho := integral_fourier_ortho m n
  have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rfl
  rw [h1, hortho]
  by_cases heq : m = n
  · rw [heq, if_pos rfl, if_pos rfl, mul_one]
    congr 1
    have hpow : r ^ (n + 1) * r ^ (n + 1) = r ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [div_mul_div_comm, ← sq, hpow]
  · rw [if_neg heq, if_neg heq, mul_zero]

/-- Elementary Parseval identity for an absolutely convergent Laurent series on `‖s‖ = r`. -/
lemma parseval_laurent {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ => |c n| / r ^ (n + 1))) :
    circleL2 (fun θ : ℝ => ∑' n : ℕ, (c n : ℂ) / ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (n + 1)) =
      ∑' n : ℕ, (c n) ^ 2 / r ^ (2 * n + 2) := by
  have hf_eq : (fun θ : ℝ => ∑' n : ℕ, (c n : ℂ) / ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (n + 1)) =
      fun θ => ∑' n : ℕ, fourierMode c r n θ := by
    ext θ; congr 1; ext n; exact laurent_term_eq_fourierMode c r n θ
  have hu_norm_sum : ∀ θ : ℝ, Summable (fun n : ℕ => ‖fourierMode c r n θ‖) := fun θ =>
    hsum.congr fun n => (norm_fourierMode hr n θ).symm
  have hP_bound : ∀ p : ℕ × ℕ, ∀ θ : ℝ,
      ‖fourierMode c r p.1 θ * starRingEnd ℂ (fourierMode c r p.2 θ)‖ ≤
        (|c p.1| / r ^ (p.1 + 1)) * (|c p.2| / r ^ (p.2 + 1)) := fun p θ => by
    rw [norm_mul, Complex.norm_conj, norm_fourierMode hr, norm_fourierMode hr]
  have hB_sum : Summable (fun p : ℕ × ℕ => (|c p.1| / r ^ (p.1 + 1)) * (|c p.2| / r ^ (p.2 + 1))) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => (|c p.1| / r ^ (p.1 + 1)) * (|c p.2| / r ^ (p.2 + 1)))
      (fun p => mul_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr) _))
        (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr) _)))).mpr
      ⟨fun i => hsum.mul_left (|c i| / r ^ (i + 1)),
       (hsum.mul_right (∑' j : ℕ, |c j| / r ^ (j + 1))).congr fun i => tsum_mul_left.symm⟩
  have hP_hasSum : ∀ θ : ℝ,
      HasSum (fun p : ℕ × ℕ => fourierMode c r p.1 θ * starRingEnd ℂ (fourierMode c r p.2 θ))
        ((‖∑' n : ℕ, fourierMode c r n θ‖ ^ 2 : ℝ) : ℂ) := fun θ => by
    rw [norm_sq_tsum_eq_tsum_prod (hu_norm_sum θ)]
    exact (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => hP_bound p θ) hB_sum)).hasSum
  have hint_hasSum :
      HasSum (fun p : ℕ × ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          fourierMode c r p.1 θ * starRingEnd ℂ (fourierMode c r p.2 θ))
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖∑' n : ℕ, fourierMode c r n θ‖ ^ 2 : ℝ) : ℂ)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun p _ => (|c p.1| / r ^ (p.1 + 1)) * (|c p.2| / r ^ (p.2 + 1)))
      (fun p => (continuous_fourierMode_mul_conj c r p.1 p.2).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun θ _ => hP_bound p θ)
      (Filter.Eventually.of_forall fun _ _ => hB_sum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => hP_hasSum θ)
  have hmul_hasSum := hint_hasSum.mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hsum_diag :
      HasSum (fun p : ℕ × ℕ =>
        if p.1 = p.2 then (((c p.1) ^ 2 / r ^ (2 * p.1 + 2) : ℝ) : ℂ) else 0)
        (((circleL2 (fun θ => ∑' n : ℕ, fourierMode c r n θ) : ℝ) : ℂ)) := by
    have hrew_lhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖∑' n : ℕ, fourierMode c r n θ‖ ^ 2 : ℝ) : ℂ) =
        ((circleL2 (fun θ => ∑' n : ℕ, fourierMode c r n θ) : ℝ) : ℂ) := by
      unfold circleL2
      rw [intervalIntegral.integral_ofReal, Complex.ofReal_mul]
    rw [← hrew_lhs]
    exact hmul_hasSum.congr_fun fun p => (integral_fourierMode_mul_conj c r p.1 p.2).symm
  have hdiag_prod :
      HasSum (fun p : ℕ × ℕ =>
        if p.1 = p.2 then (((c p.1) ^ 2 / r ^ (2 * p.1 + 2) : ℝ) : ℂ) else 0)
        (((∑' n : ℕ, (c n) ^ 2 / r ^ (2 * n + 2) : ℝ) : ℂ)) :=
    hasSum_diag_prod (Complex.hasSum_ofReal.mpr (summable_sq_div_of_summable_abs_div hr hsum).hasSum)
  rw [hf_eq]
  exact Complex.ofReal_injective (hsum_diag.unique hdiag_prod)

/-- Elementary Minkowski inequality for `circleL2` on continuous functions. -/
lemma sqrt_circleL2_add_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt (circleL2 (fun θ => f θ + g θ)) ≤
      Real.sqrt (circleL2 f) + Real.sqrt (circleL2 g) := by
  have hpi0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := div_nonneg zero_le_one (by linarith [Real.pi_pos])
  have h0le : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  -- Cauchy-Schwarz: `(1/(2π)) ∫ ‖f‖‖g‖ ≤ √(circleL2 f) * √(circleL2 g)`
  have hcs : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ * ‖g θ‖ ≤
      Real.sqrt (circleL2 f) * Real.sqrt (circleL2 g) := by
    let A := circleL2 f
    let B := circleL2 g
    let I := (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ * ‖g θ‖
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := fun t => by
      have hnn : 0 ≤ (1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (t * ‖f θ‖ - ‖g θ‖) ^ 2 :=
        mul_nonneg hpi0 (intervalIntegral.integral_nonneg h0le fun _ _ => sq_nonneg _)
      have hexp : ∀ θ : ℝ, (t * ‖f θ‖ - ‖g θ‖) ^ 2 =
          t ^ 2 * ‖f θ‖ ^ 2 - 2 * t * (‖f θ‖ * ‖g θ‖) + ‖g θ‖ ^ 2 := fun θ => by ring
      simp only [hexp] at hnn
      have hi1 : IntervalIntegrable (fun θ => t ^ 2 * ‖f θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun θ => 2 * t * (‖f θ‖ * ‖g θ‖)) MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi3 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      dsimp only [A, B, I, circleL2]
      linarith
    have hI2 : I ^ 2 ≤ A * B := by
      by_cases hA : A = 0
      · have h0 := fun t => hquad t
        simp only [hA, mul_zero, zero_sub] at h0
        have hI0 : I = 0 := by
          by_contra hIne
          have := h0 ((B + 1) / (2 * I))
          have hcalc : -(2 * ((B + 1) / (2 * I)) * I) + B = -1 := by
            field_simp [hIne]; ring
          linarith
        rw [hI0, hA]; norm_num
      · have hApos : 0 < A := lt_of_le_of_ne (circleL2_nonneg f) (Ne.symm hA)
        have h := hquad (I / A)
        have hsimp : (I / A) ^ 2 * A - 2 * (I / A) * I + B = (A * B - I ^ 2) / A := by
          field_simp [ne_of_gt hApos]; ring
        rw [hsimp, div_nonneg_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hI_nonneg : 0 ≤ I := mul_nonneg hpi0
      (intervalIntegral.integral_nonneg h0le fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq_eq : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
      rw [mul_pow, Real.sq_sqrt (circleL2_nonneg f), Real.sq_sqrt (circleL2_nonneg g)]
    have hprod_nn : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hI2, hsq_eq]
  -- Now bound `circleL2 (f + g) ≤ (√(circleL2 f) + √(circleL2 g)) ^ 2`
  have hsq_le : circleL2 (fun θ => f θ + g θ) ≤
      (Real.sqrt (circleL2 f) + Real.sqrt (circleL2 g)) ^ 2 := by
    have hpt : ∀ θ : ℝ, ‖f θ + g θ‖ ^ 2 ≤ ‖f θ‖ ^ 2 + 2 * (‖f θ‖ * ‖g θ‖) + ‖g θ‖ ^ 2 := fun θ => by
      have h1 := norm_add_le (f θ) (g θ)
      have h2 : ‖f θ + g θ‖ ^ 2 ≤ (‖f θ‖ + ‖g θ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    have hi_fg : IntervalIntegrable (fun θ => ‖f θ + g θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi1 : IntervalIntegrable (fun θ => ‖f θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun θ => 2 * (‖f θ‖ * ‖g θ‖)) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi3 : IntervalIntegrable (fun θ => ‖g θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ + g θ‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖f θ‖ ^ 2 + 2 * (‖f θ‖ * ‖g θ‖) + ‖g θ‖ ^ 2) :=
      intervalIntegral.integral_mono_on h0le hi_fg ((hi1.add hi2).add hi3) (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul] at hint_le
    have hmul_le := mul_le_mul_of_nonneg_left hint_le hpi0
    have h_rhs : (Real.sqrt (circleL2 f) + Real.sqrt (circleL2 g)) ^ 2 =
        circleL2 f + 2 * (Real.sqrt (circleL2 f) * Real.sqrt (circleL2 g)) + circleL2 g := by
      rw [add_sq, Real.sq_sqrt (circleL2_nonneg f), Real.sq_sqrt (circleL2_nonneg g)]
      ring
    rw [h_rhs]
    unfold circleL2 at hmul_le hcs ⊢
    linarith
  calc Real.sqrt (circleL2 (fun θ => f θ + g θ))
      ≤ Real.sqrt ((Real.sqrt (circleL2 f) + Real.sqrt (circleL2 g)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (circleL2 f) + Real.sqrt (circleL2 g) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Continuity of an absolutely convergent Laurent series along the circle `‖s‖ = r`. -/
lemma continuous_laurent_circle {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ => |c n| / r ^ (n + 1))) :
    Continuous (fun θ : ℝ => ∑' n : ℕ, (c n : ℂ) / ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (n + 1)) := by
  refine continuous_tsum (fun n => ?_) hsum (fun n θ => ?_)
  · have hne : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (n + 1) ≠ 0 := fun θ =>
      pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) (Complex.exp_ne_zero _))
    exact continuous_const.div (by fun_prop) hne
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hexp1 : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    rw [hexp1, mul_one]

/-- Core theorem: for any positive sequence with exponential decay `a k ≤ C * ρ^k` (`0 < ρ < 1`),
there exists `n : ℕ` with `(eSeq a n)^2 < (dSeq a n)^2`. -/
theorem exists_eSeq_sq_lt_dSeq_sq {a : ℕ → ℝ} {C ρ : ℝ}
    (hC : 0 < C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hpos : ∀ k, 0 < a k) (hdecay : ∀ k, a k ≤ C * ρ ^ k) :
    ∃ n : ℕ, (eSeq a n) ^ 2 < (dSeq a n) ^ 2 := by
  by_contra hge
  push Not at hge
  have hpos0 : ∀ k, 0 ≤ a k := fun k => le_of_lt (hpos k)
  let R₀ : ℝ := singRadius a
  have hR₀_ge : 1 - ρ ≤ R₀ := one_sub_rho_le_singRadius hC hρ0 hρ1 hpos hdecay
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_le : R₀ ≤ 1 + ρ := singRadius_le hρ0 hpos0 hdecay
  let ρ₁ : ℝ := (1 + ρ) / 2
  have hρ_lt_ρ₁ : ρ < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt_1 : ρ₁ < 1 := by dsimp only [ρ₁]; linarith
  -- Choose `ε > 0` small enough that `ρ₁ + 2 * ε * (R₀ + 1) < 1`
  let ε : ℝ := (1 - ρ₁) / (4 * (R₀ + 1))
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hcontract : ρ₁ + 2 * ε * (R₀ + 1) < 1 := by
    have hcalc : 2 * ε * (R₀ + 1) = (1 - ρ₁) / 2 := by
      dsimp only [ε]
      have hne : R₀ + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  -- Uniform bound `M₁` on `‖GtildeLaur s‖` for `R₀ < ‖s‖ ≤ R₀ + 1` and `ρ₁ ≤ ‖s + 1‖`
  let M₁ : ℝ := ∑' k : ℕ, βSeq a hR₀_pos k * (R₀ + 1) ^ k * (C / (ρ₁ - ρ) ^ (k + 1))
  have hM₁0 : 0 ≤ M₁ :=
    tsum_nonneg fun k => mul_nonneg (mul_nonneg (βSeq_nonneg a hR₀_pos k) (pow_nonneg (by linarith) k))
      (div_nonneg (le_of_lt hC) (pow_nonneg (by linarith) _))
  have hG_arc1 : ∀ s : ℂ, R₀ < ‖s‖ → ‖s‖ ≤ R₀ + 1 → ρ₁ ≤ ‖s + 1‖ →
      ‖GtildeLaur a hR₀_pos s‖ ≤ M₁ := fun s hs_gt hs_le hs_arc => by
    have heq := GtildeLaur_eq_GtildeExt hR₀_pos hC hρ0 hpos0 hdecay ⟨hs_gt, lt_of_lt_of_le hρ_lt_ρ₁ hs_arc⟩
    rw [heq]
    exact norm_GtildeExt_le hR₀_pos hC hρ0 hρ_lt_ρ₁ (by linarith) hpos0 hdecay hs_arc hs_le
  -- Slow variation threshold `N₀` for `ε`
  rcases ΦSeq_slow_variation a hR₀_pos hε0 with ⟨N₀, hN₀⟩
  -- Finite prefix bound `C₃` for error term `E`
  let C₃ : ℝ := ∑ n ∈ Finset.range N₀,
    ((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)) ^ 2 / R₀ ^ (2 * n + 2)
  have hC₃0 : 0 ≤ C₃ :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hR₀_pos) _)
  -- Uniform `L²` upper bound constant `K`
  let η : ℝ := 1 - (ρ₁ + 2 * ε * (R₀ + 1))
  have hη0 : 0 < η := by dsimp only [η]; linarith
  let K : ℝ := ((R₀ + 2) * M₁ + |ΦSeq a hR₀_pos 0 * dSeq a 0| + Real.sqrt C₃) / η
  have hK0 : 0 ≤ K :=
    div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by linarith) hM₁0) (abs_nonneg _)) (Real.sqrt_nonneg _))
      (le_of_lt hη0)
  -- Main uniform bound: for every `r ∈ (R₀, R₀ + 1)`, `∑' n, (Φ n * d n)^2 / r^(2n+2) ≤ K^2`
  have h_unif_bound : ∀ r : ℝ, R₀ < r → r < R₀ + 1 →
      ∑' n : ℕ, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2) ≤ K ^ 2 := by
    intro r hr_gt hr_lt
    have hr0 : 0 < r := lt_trans hR₀_pos hr_gt
    -- Absolute summability of `Φ n * d n / r^(n+1)` and related sequences
    obtain ⟨r₁, hR_lt1, hr₁_lt⟩ : ∃ r₁ : ℝ, R₀ < r₁ ∧ r₁ < r :=
      ⟨(R₀ + r) / 2, by linarith, by linarith⟩
    have hr₁_pos : 0 < r₁ := lt_trans hR₀_pos hR_lt1
    obtain ⟨r₂, hr₁_lt2, hr₂_lt⟩ : ∃ r₂ : ℝ, r₁ < r₂ ∧ r₂ < r :=
      ⟨(r₁ + r) / 2, by linarith, by linarith⟩
    rcases exists_growth_bound_of_gt hρ0 hpos0 hdecay hR_lt1 with ⟨Md, hMd0, hMd⟩
    let δ : ℝ := r₂ / r₁ - 1
    have hδ0 : 0 < δ := by
      dsimp only [δ]; linarith [(one_lt_div hr₁_pos).mpr hr₁_lt2]
    rcases ΦSeq_subexp a hR₀_pos hδ0 with ⟨MΦ, hMΦ0, hMΦ⟩
    have hΦd_le : ∀ n : ℕ, |ΦSeq a hR₀_pos n * dSeq a n| ≤ (MΦ * Md) * r₂ ^ n := fun n => by
      rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (one_le_ΦSeq a hR₀_pos n))]
      have h1δ : (1 + δ) * r₁ = r₂ := by
        dsimp only [δ]; have hne : r₁ ≠ 0 := ne_of_gt hr₁_pos; field_simp [hne]; ring
      calc ΦSeq a hR₀_pos n * |dSeq a n|
          ≤ (MΦ * (1 + δ) ^ n) * (Md * r₁ ^ n) :=
            mul_le_mul (hMΦ n) (hMd n) (abs_nonneg _) (mul_nonneg hMΦ0 (pow_nonneg (by linarith) n))
        _ = (MΦ * Md) * ((1 + δ) * r₁) ^ n := by rw [mul_pow]; ring
        _ = (MΦ * Md) * r₂ ^ n := by rw [h1δ]
    have hsum_Φd : Summable (fun n : ℕ => |ΦSeq a hR₀_pos n * dSeq a n| / r ^ (n + 1)) := by
      have hgeo : Summable (fun n : ℕ => (MΦ * Md / r) * (r₂ / r) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg (by linarith) (le_of_lt hr0))
          ((div_lt_one hr0).mpr hr₂_lt)).mul_left (MΦ * Md / r)
      refine Summable.of_nonneg_of_le
        (fun n => div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr0) _))
        (fun n => ?_) hgeo
      calc |ΦSeq a hR₀_pos n * dSeq a n| / r ^ (n + 1)
          ≤ ((MΦ * Md) * r₂ ^ n) / r ^ (n + 1) :=
            div_le_div_of_nonneg_right (hΦd_le n) (pow_nonneg (le_of_lt hr0) _)
        _ = (MΦ * Md / r) * (r₂ / r) ^ n := by rw [pow_succ', div_pow]; ring
    have hsum_Φd_shift : Summable (fun n : ℕ => |ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1)| / r ^ (n + 1)) := by
      have h1 := ((summable_nat_add_iff 1).mpr hsum_Φd).mul_left r
      refine h1.congr fun n => ?_
      have hpow : r ^ (n + 1 + 1) = r * r ^ (n + 1) := by rw [pow_succ']
      rw [hpow, ← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt hr0)]
    have hsum_E : Summable (fun n : ℕ => |(ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)| / r ^ (n + 1)) := by
      refine Summable.of_nonneg_of_le
        (fun n => div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr0) _))
        (fun n => ?_) hsum_Φd_shift
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hr0) _)
      rw [abs_mul, abs_mul, abs_of_nonneg (ΦSeq_nonneg_diff a hR₀_pos n),
        abs_of_nonneg (le_trans zero_le_one (one_le_ΦSeq a hR₀_pos (n + 1)))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      linarith [one_le_ΦSeq a hR₀_pos n]
    have hsum_Φe : Summable (fun n : ℕ => |ΦSeq a hR₀_pos n * eSeq a n| / r ^ (n + 1)) := by
      refine Summable.of_nonneg_of_le
        (fun n => div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr0) _))
        (fun n => ?_) (hsum_Φd.add (hsum_Φd_shift.add hsum_E))
      have heq : ΦSeq a hR₀_pos n * eSeq a n =
          ΦSeq a hR₀_pos n * dSeq a n + ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1) -
            (ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1) := by
        rw [eSeq_eq_dSeq_add]; ring
      rw [heq]
      have htri : |ΦSeq a hR₀_pos n * dSeq a n + ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1) -
            (ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)| ≤
          |ΦSeq a hR₀_pos n * dSeq a n| +
            (|ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1)| +
             |(ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)|) := by
        have h1 := abs_sub (ΦSeq a hR₀_pos n * dSeq a n + ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1))
          ((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1))
        have h2 := abs_add_le (ΦSeq a hR₀_pos n * dSeq a n) (ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1))
        linarith
      calc _ ≤ _ / r ^ (n + 1) := div_le_div_of_nonneg_right htri (pow_nonneg (le_of_lt hr0) _)
        _ = _ := by ring
    -- Define the 3 functions on `θ ∈ ℝ`
    let s : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp (I * (θ : ℂ))
    let fG : ℝ → ℂ := fun θ => ∑' n : ℕ, ((ΦSeq a hR₀_pos n * dSeq a n : ℝ) : ℂ) / (s θ) ^ (n + 1)
    let fH : ℝ → ℂ := fun θ => ∑' n : ℕ, ((ΦSeq a hR₀_pos n * eSeq a n : ℝ) : ℂ) / (s θ) ^ (n + 1)
    let fE : ℝ → ℂ := fun θ =>
      ∑' n : ℕ, (((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1) : ℝ) : ℂ) / (s θ) ^ (n + 1)
    have hs_norm : ∀ θ : ℝ, ‖s θ‖ = r := fun θ => by
      simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hexp1 : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hexp1, mul_one]
    have hs_ne : ∀ θ : ℝ, s θ ≠ 0 := fun θ => by
      intro h0; have := hs_norm θ; rw [h0, norm_zero] at this; linarith
    -- Pointwise identity `fH θ = (s θ + 1) * fG θ - (Φ 0 * d 0 : ℂ) - fE θ`
    have hpt_id : ∀ θ : ℝ, fH θ = (s θ + 1) * fG θ + (-((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ) - fE θ) := by
      intro θ
      have hS1 : Summable (fun n : ℕ => ((ΦSeq a hR₀_pos n * dSeq a n : ℝ) : ℂ) / (s θ) ^ (n + 1)) :=
        Summable.of_norm (hsum_Φd.congr fun n => by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hs_norm])
      have hS2 : Summable (fun n : ℕ => ((ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1) : ℝ) : ℂ) / (s θ) ^ (n + 1)) :=
        Summable.of_norm (hsum_Φd_shift.congr fun n => by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hs_norm])
      have hS3 : Summable (fun n : ℕ =>
          (((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1) : ℝ) : ℂ) / (s θ) ^ (n + 1)) :=
        Summable.of_norm (hsum_E.congr fun n => by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, hs_norm])
      have hshift : s θ * fG θ = ((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ) +
          ∑' n : ℕ, ((ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1) : ℝ) : ℂ) / (s θ) ^ (n + 1) := by
        dsimp only [fG]
        rw [hS1.tsum_eq_zero_add, mul_add]
        have h0 : s θ * (((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ) / (s θ) ^ (0 + 1)) =
            ((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ) := by
          rw [pow_one, mul_div_cancel₀ _ (hs_ne θ)]
        rw [h0, ← tsum_mul_left]
        congr 1; congr 1; ext n
        rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ (hs_ne θ)]
      have hH_split : fH θ = fG θ +
          (∑' n : ℕ, ((ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1) : ℝ) : ℂ) / (s θ) ^ (n + 1)) - fE θ := by
        dsimp only [fH, fG, fE]
        rw [← hS1.tsum_add hS2, ← (hS1.add hS2).tsum_sub hS3]
        congr 1; ext n
        have heq : ΦSeq a hR₀_pos n * eSeq a n =
            ΦSeq a hR₀_pos n * dSeq a n + ΦSeq a hR₀_pos (n + 1) * dSeq a (n + 1) -
              (ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1) := by
          rw [eSeq_eq_dSeq_add]; ring
        rw [heq]; push_cast; ring
      linear_combination hH_split - hshift
    -- Parseval identities for `fG`, `fH`, `fE`
    have hP_G : circleL2 fG = ∑' n : ℕ, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2) :=
      parseval_laurent hr0 hsum_Φd
    have hP_H : circleL2 fH = ∑' n : ℕ, (ΦSeq a hR₀_pos n * eSeq a n) ^ 2 / r ^ (2 * n + 2) :=
      parseval_laurent hr0 hsum_Φe
    have hP_E : circleL2 fE = ∑' n : ℕ,
        ((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)) ^ 2 / r ^ (2 * n + 2) :=
      parseval_laurent hr0 hsum_E
    have hsq_G_sum : Summable (fun n : ℕ => (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)) :=
      summable_sq_div_of_summable_abs_div hr0 hsum_Φd
    have hsq_H_sum : Summable (fun n : ℕ => (ΦSeq a hR₀_pos n * eSeq a n) ^ 2 / r ^ (2 * n + 2)) :=
      summable_sq_div_of_summable_abs_div hr0 hsum_Φe
    have hsq_E_sum : Summable (fun n : ℕ =>
        ((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)) ^ 2 / r ^ (2 * n + 2)) :=
      summable_sq_div_of_summable_abs_div hr0 hsum_E
    -- Lower bound: `√(circleL2 fG) ≤ √(circleL2 fH)` from `d_n^2 ≤ e_n^2`
    have hG_le_H : Real.sqrt (circleL2 fG) ≤ Real.sqrt (circleL2 fH) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hP_G, hP_H]
      refine hsq_G_sum.tsum_le_tsum (fun n => ?_) hsq_H_sum
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hr0) _)
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (hge n) (sq_nonneg _)
    -- Continuity of `fG`, `fE`, `s`
    have hcont_G : Continuous fG := continuous_laurent_circle hr0 hsum_Φd
    have hcont_E : Continuous fE := continuous_laurent_circle hr0 hsum_E
    have hcont_s : Continuous s := by dsimp only [s]; fun_prop
    -- Upper bound by Minkowski
    have hH_le_sum : Real.sqrt (circleL2 fH) ≤
        Real.sqrt (circleL2 (fun θ => (s θ + 1) * fG θ)) +
          |ΦSeq a hR₀_pos 0 * dSeq a 0| + Real.sqrt (circleL2 fE) := by
      have hrew : fH = fun θ => (s θ + 1) * fG θ + (-((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ) + (-fE θ)) := by
        ext θ; rw [hpt_id θ]; ring
      rw [hrew]
      have h1 := sqrt_circleL2_add_le
        (f := fun θ => (s θ + 1) * fG θ)
        (g := fun θ => -((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ) + (-fE θ))
        ((hcont_s.add continuous_const).mul hcont_G)
        (continuous_const.add hcont_E.neg)
      have h2 := sqrt_circleL2_add_le
        (f := fun _ : ℝ => -((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ))
        (g := fun θ => -fE θ) continuous_const hcont_E.neg
      have hconst_L2 : Real.sqrt (circleL2 (fun _ : ℝ => -((ΦSeq a hR₀_pos 0 * dSeq a 0 : ℝ) : ℂ))) =
          |ΦSeq a hR₀_pos 0 * dSeq a 0| := by
        unfold circleL2
        simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by linarith only [Real.pi_pos]
        have hcalc : 1 / (2 * Real.pi) * (2 * Real.pi * |ΦSeq a hR₀_pos 0 * dSeq a 0| ^ 2) =
            |ΦSeq a hR₀_pos 0 * dSeq a 0| ^ 2 := by field_simp [hpi]
        rw [hcalc, Real.sqrt_sq (abs_nonneg _)]
      have hneg_L2 : circleL2 (fun θ => -fE θ) = circleL2 fE := by
        unfold circleL2; simp only [norm_neg]
      rw [hconst_L2, hneg_L2] at h2
      linarith only [h1, h2]
    -- Term 1 bound: `√(circleL2 ((s + 1) * fG)) ≤ ρ₁ * √(circleL2 fG) + (R₀ + 2) * M₁`
    have hT1 : Real.sqrt (circleL2 (fun θ => (s θ + 1) * fG θ)) ≤
        ρ₁ * Real.sqrt (circleL2 fG) + (R₀ + 2) * M₁ := by
      have hpt : ∀ θ : ℝ, ‖(s θ + 1) * fG θ‖ ^ 2 ≤ ρ₁ ^ 2 * ‖fG θ‖ ^ 2 + ((R₀ + 2) * M₁) ^ 2 := by
        intro θ
        rw [norm_mul, mul_pow]
        by_cases harc : ‖s θ + 1‖ < ρ₁
        · have h1 : ‖s θ + 1‖ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt harc) 2
          nlinarith only [h1, sq_nonneg ‖fG θ‖, sq_nonneg ((R₀ + 2) * M₁)]
        · push Not at harc
          have hs_gt : R₀ < ‖s θ‖ := by rw [hs_norm]; exact hr_gt
          have hs_le : ‖s θ‖ ≤ R₀ + 1 := by rw [hs_norm]; exact le_of_lt hr_lt
          have hG_le : ‖fG θ‖ ≤ M₁ := hG_arc1 (s θ) hs_gt hs_le harc
          have hs1_le : ‖s θ + 1‖ ≤ R₀ + 2 := by
            calc ‖s θ + 1‖ ≤ ‖s θ‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ = r + 1 := by rw [hs_norm, norm_one]
              _ ≤ R₀ + 2 := by linarith only [hr_lt]
          have hprod : ‖s θ + 1‖ * ‖fG θ‖ ≤ (R₀ + 2) * M₁ :=
            mul_le_mul hs1_le hG_le (norm_nonneg _) (by linarith only [hR₀_pos])
          have hsq : (‖s θ + 1‖ * ‖fG θ‖) ^ 2 ≤ ((R₀ + 2) * M₁) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod 2
          rw [mul_pow] at hsq
          nlinarith only [hsq, sq_nonneg (ρ₁ * ‖fG θ‖)]
      have h0le : (0 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_pos]
      have hpi0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := div_nonneg zero_le_one (by linarith only [Real.pi_pos])
      have hi_lhs : IntervalIntegrable (fun θ => ‖(s θ + 1) * fG θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable ((((hcont_s.add continuous_const).mul hcont_G).norm).pow 2) _ _
      have hi1 : IntervalIntegrable (fun θ => ρ₁ ^ 2 * ‖fG θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (continuous_const.mul (hcont_G.norm.pow 2)) _ _
      have hint := intervalIntegral.integral_mono_on h0le hi_lhs (hi1.add intervalIntegrable_const)
        (fun θ _ => hpt θ)
      rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      have hL2 : circleL2 (fun θ => (s θ + 1) * fG θ) ≤
          ρ₁ ^ 2 * circleL2 fG + ((R₀ + 2) * M₁) ^ 2 := by
        unfold circleL2
        have hmul := mul_le_mul_of_nonneg_left hint hpi0
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by linarith only [Real.pi_pos]
        have hsimp : 1 / (2 * Real.pi) * (2 * Real.pi * ((R₀ + 2) * M₁) ^ 2) = ((R₀ + 2) * M₁) ^ 2 := by
          field_simp [hpi]
        linarith only [hmul, hsimp]
      have hsq : circleL2 (fun θ => (s θ + 1) * fG θ) ≤
          (ρ₁ * Real.sqrt (circleL2 fG) + (R₀ + 2) * M₁) ^ 2 := by
        have hnn1 : 0 ≤ ρ₁ * Real.sqrt (circleL2 fG) := mul_nonneg (by linarith only [hρ0, hρ_lt_ρ₁]) (Real.sqrt_nonneg _)
        have hnn2 : 0 ≤ (R₀ + 2) * M₁ := mul_nonneg (by linarith only [hR₀_pos]) hM₁0
        have hexp : (ρ₁ * Real.sqrt (circleL2 fG) + (R₀ + 2) * M₁) ^ 2 =
            ρ₁ ^ 2 * circleL2 fG + 2 * (ρ₁ * Real.sqrt (circleL2 fG)) * ((R₀ + 2) * M₁) +
              ((R₀ + 2) * M₁) ^ 2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt (circleL2_nonneg fG)]
        nlinarith only [hL2, hexp, hnn1, hnn2]
      calc Real.sqrt (circleL2 (fun θ => (s θ + 1) * fG θ))
          ≤ Real.sqrt ((ρ₁ * Real.sqrt (circleL2 fG) + (R₀ + 2) * M₁) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ρ₁ * Real.sqrt (circleL2 fG) + (R₀ + 2) * M₁ :=
          Real.sqrt_sq (add_nonneg (mul_nonneg (by linarith only [hρ0, hρ_lt_ρ₁]) (Real.sqrt_nonneg _))
            (mul_nonneg (by linarith only [hR₀_pos]) hM₁0))
    -- Term 3 bound: `√(circleL2 fE) ≤ 2 * ε * (R₀ + 1) * √(circleL2 fG) + √C₃`
    have hT3 : Real.sqrt (circleL2 fE) ≤
        2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG) + Real.sqrt C₃ := by
      have hL2_E : circleL2 fE ≤ C₃ + (2 * ε * (R₀ + 1)) ^ 2 * circleL2 fG := by
        rw [hP_E, ← hsq_E_sum.sum_add_tsum_nat_add N₀]
        have hpref : ∑ n ∈ Finset.range N₀,
            ((ΦSeq a hR₀_pos (n + 1) - ΦSeq a hR₀_pos n) * dSeq a (n + 1)) ^ 2 / r ^ (2 * n + 2) ≤ C₃ := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hR₀_pos _)
            (pow_le_pow_left₀ (le_of_lt hR₀_pos) (le_of_lt hr_gt) _)
        have htail_le : ∑' i : ℕ,
            ((ΦSeq a hR₀_pos (i + N₀ + 1) - ΦSeq a hR₀_pos (i + N₀)) * dSeq a (i + N₀ + 1)) ^ 2 /
              r ^ (2 * (i + N₀) + 2) ≤ (2 * ε * (R₀ + 1)) ^ 2 * circleL2 fG := by
          have hG_shift : Summable (fun i : ℕ =>
              (2 * ε * r) ^ 2 * ((ΦSeq a hR₀_pos (i + (N₀ + 1)) * dSeq a (i + (N₀ + 1))) ^ 2 /
                r ^ (2 * (i + (N₀ + 1)) + 2))) :=
            ((summable_nat_add_iff (N₀ + 1)).mpr hsq_G_sum).mul_left ((2 * ε * r) ^ 2)
          have hstep : ∀ i : ℕ,
              ((ΦSeq a hR₀_pos (i + N₀ + 1) - ΦSeq a hR₀_pos (i + N₀)) * dSeq a (i + N₀ + 1)) ^ 2 /
                r ^ (2 * (i + N₀) + 2) ≤
              (2 * ε * r) ^ 2 * ((ΦSeq a hR₀_pos (i + (N₀ + 1)) * dSeq a (i + (N₀ + 1))) ^ 2 /
                r ^ (2 * (i + (N₀ + 1)) + 2)) := by
            intro i
            have hsv := hN₀ (i + N₀) (Nat.le_add_left N₀ i)
            have hdiff_nn := ΦSeq_nonneg_diff a hR₀_pos (i + N₀)
            have hsq1 : ((ΦSeq a hR₀_pos (i + N₀ + 1) - ΦSeq a hR₀_pos (i + N₀)) * dSeq a (i + N₀ + 1)) ^ 2 ≤
                (2 * ε * ΦSeq a hR₀_pos (i + N₀ + 1) * dSeq a (i + N₀ + 1)) ^ 2 := by
              rw [mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdiff_nn hsv 2) (sq_nonneg _)
            have hrew_idx : i + N₀ + 1 = i + (N₀ + 1) := by omega
            have hpow : r ^ (2 * (i + (N₀ + 1)) + 2) = r ^ 2 * r ^ (2 * (i + N₀) + 2) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            calc ((ΦSeq a hR₀_pos (i + N₀ + 1) - ΦSeq a hR₀_pos (i + N₀)) * dSeq a (i + N₀ + 1)) ^ 2 /
                  r ^ (2 * (i + N₀) + 2)
                ≤ (2 * ε * ΦSeq a hR₀_pos (i + N₀ + 1) * dSeq a (i + N₀ + 1)) ^ 2 /
                  r ^ (2 * (i + N₀) + 2) :=
                  div_le_div_of_nonneg_right hsq1 (pow_nonneg (le_of_lt hr0) _)
              _ = (2 * ε * r) ^ 2 * ((ΦSeq a hR₀_pos (i + (N₀ + 1)) * dSeq a (i + (N₀ + 1))) ^ 2 /
                  (r ^ 2 * r ^ (2 * (i + N₀) + 2))) := by
                  rw [hrew_idx]
                  have hr2ne : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr0)
                  field_simp [hr2ne]
          calc ∑' i : ℕ, ((ΦSeq a hR₀_pos (i + N₀ + 1) - ΦSeq a hR₀_pos (i + N₀)) * dSeq a (i + N₀ + 1)) ^ 2 /
                r ^ (2 * (i + N₀) + 2)
              ≤ ∑' i : ℕ, (2 * ε * r) ^ 2 * ((ΦSeq a hR₀_pos (i + (N₀ + 1)) * dSeq a (i + (N₀ + 1))) ^ 2 /
                r ^ (2 * (i + (N₀ + 1)) + 2)) :=
                ((summable_nat_add_iff N₀).mpr hsq_E_sum).tsum_le_tsum hstep hG_shift
            _ = (2 * ε * r) ^ 2 * ∑' i : ℕ,
                (ΦSeq a hR₀_pos (i + (N₀ + 1)) * dSeq a (i + (N₀ + 1))) ^ 2 /
                  r ^ (2 * (i + (N₀ + 1)) + 2) := tsum_mul_left
            _ ≤ (2 * ε * r) ^ 2 * circleL2 fG := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                rw [hP_G, ← hsq_G_sum.sum_add_tsum_nat_add (N₀ + 1)]
                have hnn : 0 ≤ ∑ n ∈ Finset.range (N₀ + 1),
                    (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2) :=
                  Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hr0) _)
                linarith only [hnn]
            _ ≤ (2 * ε * (R₀ + 1)) ^ 2 * circleL2 fG := by
                refine mul_le_mul_of_nonneg_right ?_ (circleL2_nonneg fG)
                exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hε0, hr_lt]) 2
        linarith only [hpref, htail_le]
      have hsq : circleL2 fE ≤ (2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG) + Real.sqrt C₃) ^ 2 := by
        have hnn1 : 0 ≤ 2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG) := by positivity
        have hnn2 : 0 ≤ Real.sqrt C₃ := Real.sqrt_nonneg _
        have hexp : (2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG) + Real.sqrt C₃) ^ 2 =
            (2 * ε * (R₀ + 1)) ^ 2 * circleL2 fG +
              2 * (2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG)) * Real.sqrt C₃ + C₃ := by
          rw [add_sq, mul_pow, Real.sq_sqrt (circleL2_nonneg fG), Real.sq_sqrt hC₃0]
        nlinarith only [hL2_E, hexp, hnn1, hnn2]
      calc Real.sqrt (circleL2 fE)
          ≤ Real.sqrt ((2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG) + Real.sqrt C₃) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 2 * ε * (R₀ + 1) * Real.sqrt (circleL2 fG) + Real.sqrt C₃ :=
            Real.sqrt_sq (add_nonneg (by positivity) (Real.sqrt_nonneg _))
    -- Combine: `η * √(circleL2 fG) ≤ (R₀ + 2) * M₁ + |Φ 0 * d 0| + √C₃`
    have hcomb : η * Real.sqrt (circleL2 fG) ≤
        (R₀ + 2) * M₁ + |ΦSeq a hR₀_pos 0 * dSeq a 0| + Real.sqrt C₃ := by
      dsimp only [η]
      linarith only [hG_le_H, hH_le_sum, hT1, hT3]
    have hsqrt_le : Real.sqrt (circleL2 fG) ≤ K := by
      dsimp only [K]
      exact (le_div_iff₀ hη0).mpr (by linarith only [hcomb])
    rw [← hP_G]
    calc circleL2 fG = (Real.sqrt (circleL2 fG)) ^ 2 := (Real.sq_sqrt (circleL2_nonneg fG)).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  -- Now contradict `h_unif_bound` using `J` sparse terms where `Φ(n_j) * |d(n_j)| / R₀^{n_j} ≥ 1`!
  obtain ⟨J, hJ⟩ := exists_nat_gt (K ^ 2 * R₀ ^ 2 + 1)
  let S : Finset ℕ := (Finset.Ico 3 (3 + J)).image (nSeq a hR₀_pos)
  have hS_card : S.card = J := by
    rw [Finset.card_image_of_injective _ (nSeq_strictMono a hR₀_pos).injective, Nat.card_Ico]
    omega
  -- Finite sum at `R₀` is `≥ J / R₀^2 > K^2`
  have hF_at_R₀ : K ^ 2 <
      ∑ n ∈ S, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / R₀ ^ (2 * n + 2) := by
    have hterm : ∀ n ∈ S, 1 / R₀ ^ 2 ≤ (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / R₀ ^ (2 * n + 2) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
      have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
      have hge1 := one_le_ΦSeq_mul_dSeq_div a hR₀_pos hj3
      have hsq1 : (1 : ℝ) ≤ (ΦSeq a hR₀_pos (nSeq a hR₀_pos j) * dSeq a (nSeq a hR₀_pos j)) ^ 2 /
          R₀ ^ (2 * nSeq a hR₀_pos j) := by
        have h1 : (1 : ℝ) ^ 2 ≤ (ΦSeq a hR₀_pos (nSeq a hR₀_pos j) * |dSeq a (nSeq a hR₀_pos j)| /
            R₀ ^ nSeq a hR₀_pos j) ^ 2 := pow_le_pow_left₀ zero_le_one hge1 2
        rw [one_pow, div_pow, mul_pow, sq_abs, ← mul_pow, ← pow_mul, mul_comm (nSeq a hR₀_pos j) 2] at h1
        exact h1
      have hpow : R₀ ^ (2 * nSeq a hR₀_pos j + 2) = R₀ ^ (2 * nSeq a hR₀_pos j) * R₀ ^ 2 := by
        rw [pow_add]
      rw [hpow, ← div_div]
      exact div_le_div_of_nonneg_right hsq1 (pow_nonneg (le_of_lt hR₀_pos) 2)
    have hsum_ge : (J : ℝ) / R₀ ^ 2 ≤
        ∑ n ∈ S, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / R₀ ^ (2 * n + 2) := by
      calc (J : ℝ) / R₀ ^ 2 = ∑ _n ∈ S, (1 / R₀ ^ 2) := by
            rw [Finset.sum_const, hS_card, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ S, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / R₀ ^ (2 * n + 2) :=
            Finset.sum_le_sum hterm
    have hlt : K ^ 2 < (J : ℝ) / R₀ ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hR₀_pos 2)]
      linarith
    exact lt_of_lt_of_le hlt hsum_ge
  -- By continuity of this finite sum at `r = R₀`, pick `r ∈ (R₀, R₀ + 1)` where finite sum `> K^2`!
  let F : ℝ → ℝ := fun r => ∑ n ∈ S, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)
  have hF_cont : ContinuousAt F R₀ := by
    have hterm_cont : ∀ n : ℕ,
        ContinuousAt (fun r : ℝ => (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)) R₀ :=
      fun n => continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ (ne_of_gt hR₀_pos))
    have hsum_cont : ∀ T : Finset ℕ,
        ContinuousAt (fun r : ℝ => ∑ n ∈ T, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)) R₀ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert x T hx ih =>
        have hrew : (fun r : ℝ => ∑ n ∈ insert x T, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)) =
            fun r => (ΦSeq a hR₀_pos x * dSeq a x) ^ 2 / r ^ (2 * x + 2) +
              ∑ n ∈ T, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2) := by
          ext r; exact Finset.sum_insert hx
        rw [hrew]
        exact (hterm_cont x).add ih
    exact hsum_cont S
  have hnhds : {r : ℝ | K ^ 2 < F r} ∈ 𝓝 R₀ :=
    hF_cont.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hF_at_R₀)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δr, hδr0, hball⟩
  let r : ℝ := R₀ + min (δr / 2) (1 / 2)
  have hr_gt : R₀ < r := by dsimp only [r]; linarith [lt_min (half_pos hδr0) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hr_lt : r < R₀ + 1 := by dsimp only [r]; linarith [min_le_right (δr / 2) (1 / 2 : ℝ)]
  have hr_ball : r ∈ Metric.ball R₀ δr := by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : r - R₀ = min (δr / 2) (1 / 2) := by dsimp only [r]; ring
    rw [h1, abs_of_pos (lt_min (half_pos hδr0) (by norm_num))]
    linarith [min_le_left (δr / 2) (1 / 2 : ℝ)]
  have hF_gt : K ^ 2 < F r := hball hr_ball
  -- Finally `F r ≤ ∑' n, (Φ n * d n)^2 / r^(2n+2) ≤ K^2`, contradiction!
  have hr0 : 0 < r := lt_trans hR₀_pos hr_gt
  have hsum_sq : Summable (fun n : ℕ => (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)) := by
    obtain ⟨r₁, hR_lt1, hr₁_lt⟩ : ∃ r₁ : ℝ, R₀ < r₁ ∧ r₁ < r := ⟨(R₀ + r) / 2, by linarith, by linarith⟩
    have hr₁_pos : 0 < r₁ := lt_trans hR₀_pos hR_lt1
    obtain ⟨r₂, hr₁_lt2, hr₂_lt⟩ : ∃ r₂ : ℝ, r₁ < r₂ ∧ r₂ < r := ⟨(r₁ + r) / 2, by linarith, by linarith⟩
    rcases exists_growth_bound_of_gt hρ0 hpos0 hdecay hR_lt1 with ⟨Md, hMd0, hMd⟩
    let δ : ℝ := r₂ / r₁ - 1
    have hδ0 : 0 < δ := by dsimp only [δ]; linarith [(one_lt_div hr₁_pos).mpr hr₁_lt2]
    rcases ΦSeq_subexp a hR₀_pos hδ0 with ⟨MΦ, hMΦ0, hMΦ⟩
    have hgeo : Summable (fun n : ℕ => ((MΦ * Md) ^ 2 / r ^ 2) * ((r₂ / r) ^ 2) ^ n) :=
      (summable_geometric_of_lt_one (sq_nonneg _)
        (by
          have h1 : r₂ / r < 1 := (div_lt_one hr0).mpr hr₂_lt
          have h0 : 0 ≤ r₂ / r := div_nonneg (by linarith) (le_of_lt hr0)
          nlinarith)).mul_left ((MΦ * Md) ^ 2 / r ^ 2)
    refine Summable.of_nonneg_of_le
      (fun n => div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hr0) _)) (fun n => ?_) hgeo
    have h1δ : (1 + δ) * r₁ = r₂ := by
      dsimp only [δ]; have hne : r₁ ≠ 0 := ne_of_gt hr₁_pos; field_simp [hne]; ring
    have hbound : |ΦSeq a hR₀_pos n * dSeq a n| ≤ (MΦ * Md) * r₂ ^ n := by
      rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (one_le_ΦSeq a hR₀_pos n))]
      calc ΦSeq a hR₀_pos n * |dSeq a n|
          ≤ (MΦ * (1 + δ) ^ n) * (Md * r₁ ^ n) :=
            mul_le_mul (hMΦ n) (hMd n) (abs_nonneg _) (mul_nonneg hMΦ0 (pow_nonneg (by linarith) n))
        _ = (MΦ * Md) * ((1 + δ) * r₁) ^ n := by rw [mul_pow]; ring
        _ = (MΦ * Md) * r₂ ^ n := by rw [h1δ]
    have hsq_b : (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 ≤ ((MΦ * Md) * r₂ ^ n) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    calc (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2)
        ≤ ((MΦ * Md) * r₂ ^ n) ^ 2 / r ^ (2 * n + 2) :=
          div_le_div_of_nonneg_right hsq_b (pow_nonneg (le_of_lt hr0) _)
      _ = ((MΦ * Md) ^ 2 / r ^ 2) * ((r₂ / r) ^ 2) ^ n := by
          rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, div_pow]
          have hrew : n * 2 = 2 * n := mul_comm n 2
          rw [hrew]; ring
  have hF_le : F r ≤ ∑' n : ℕ, (ΦSeq a hR₀_pos n * dSeq a n) ^ 2 / r ^ (2 * n + 2) :=
    hsum_sq.sum_le_tsum S (fun n _ => div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hr0) _))
  linarith [h_unif_bound r hr_gt hr_lt]

theorem main_proof :
    ∀ a : ℕ → ℝ, (∀ k, 0 < a k) → OMA.S_mo_171394.Unimodal a → OMA.S_mo_171394.LogConcave a →
      ∃ n : ℕ, OMA.S_mo_171394.S1 a n * OMA.S_mo_171394.S2 a n < 0 := by
  intro a hpos huni hlc
  rcases exists_exp_decay hpos huni hlc with ⟨C, ρ, hC, hρ0, hρ1, hdecay⟩
  rcases exists_eSeq_sq_lt_dSeq_sq hC hρ0 hρ1 hpos hdecay with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [S1_mul_S2_eq]
  linarith

end MO171394

theorem OMA.solution : type_of% @OMA.S_mo_171394.main := MO171394.main_proof
