import OMAStatements.S_mo_499531
import Mathlib

private lemma step_bound {A : Type} [AddCommGroup A] {h : A → ℝ} {C : ℝ}
    (hbd : ∀ P : A, |h (2 • P) - 4 * h P| ≤ C) (P : A) (n : ℕ) :
    |(1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 1) * h ((2 ^ (n + 1)) • P) -
      (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P)| ≤ (C / 12) * (4 : ℝ)⁻¹ ^ n := by
  have hmul : (2 ^ (n + 1)) • P = 2 • ((2 ^ n) • P) := by
    rw [pow_succ', mul_smul]
  rw [hmul, pow_succ]
  have heq : (1 / 3 : ℝ) * ((4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹) * h (2 • ((2 ^ n) • P)) -
      (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P) =
      ((1 / 12 : ℝ) * (4 : ℝ)⁻¹ ^ n) * (h (2 • ((2 ^ n) • P)) - 4 * h ((2 ^ n) • P)) := by
    ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  calc ((1 / 12 : ℝ) * (4 : ℝ)⁻¹ ^ n) * |h (2 • ((2 ^ n) • P)) - 4 * h ((2 ^ n) • P)|
      ≤ ((1 / 12 : ℝ) * (4 : ℝ)⁻¹ ^ n) * C :=
        mul_le_mul_of_nonneg_left (hbd ((2 ^ n) • P)) (by positivity)
    _ = (C / 12) * (4 : ℝ)⁻¹ ^ n := by ring

theorem OMA.solution : type_of% @OMA.S_mo_499531.main := by
  intro A _ h C hC hbd
  let seq : A → ℕ → ℝ := fun P n ↦ (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P)
  have hdiff_sum : ∀ P : A, Summable (fun n : ℕ ↦ ‖seq P (n + 1) - seq P n‖) := fun P ↦ by
    have hg : Summable (fun n : ℕ ↦ (C / 12) * (4 : ℝ)⁻¹ ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C / 12)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg
    simpa [seq, Real.norm_eq_abs] using step_bound hbd P n
  have hdiff_s : ∀ P : A, Summable (fun n : ℕ ↦ seq P (n + 1) - seq P n) :=
    fun P ↦ (hdiff_sum P).of_norm
  let hHat : A → ℝ := fun P ↦ seq P 0 + ∑' n : ℕ, (seq P (n + 1) - seq P n)
  have htend : ∀ P : A, Filter.Tendsto (seq P) Filter.atTop (nhds (hHat P)) := fun P ↦ by
    have htel : ∀ N : ℕ, seq P N = seq P 0 + ∑ n ∈ Finset.range N, (seq P (n + 1) - seq P n) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        ring
    have hhs := (hdiff_s P).hasSum.tendsto_sum_nat
    have hadd := hhs.const_add (seq P 0)
    exact hadd.congr fun N ↦ (htel N).symm
  have happrox : ∀ P : A, |hHat P - (1 / 3 : ℝ) * h P| ≤ C / 9 := fun P ↦ by
    have h0 : seq P 0 = (1 / 3 : ℝ) * h P := by simp [seq]
    rw [show hHat P - (1 / 3 : ℝ) * h P = ∑' n : ℕ, (seq P (n + 1) - seq P n) by simp [hHat, h0]]
    have hg : Summable (fun n : ℕ ↦ (C / 12) * (4 : ℝ)⁻¹ ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C / 12)
    have hle1 : |∑' n : ℕ, (seq P (n + 1) - seq P n)| ≤ ∑' n : ℕ, |seq P (n + 1) - seq P n| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hdiff_sum P)
    have hle2 : ∑' n : ℕ, |seq P (n + 1) - seq P n| ≤ ∑' n : ℕ, (C / 12) * (4 : ℝ)⁻¹ ^ n :=
      Summable.tsum_le_tsum (fun n ↦ step_bound hbd P n)
        (by simpa [Real.norm_eq_abs] using hdiff_sum P) hg
    have hg_eq : ∑' n : ℕ, (C / 12) * (4 : ℝ)⁻¹ ^ n = C / 9 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring
    linarith
  have hscale : ∀ P : A, hHat (2 • P) = 4 * hHat P := fun P ↦ by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ seq P (n + 1)) Filter.atTop (nhds (hHat P)) :=
      (htend P).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 4 * seq P (n + 1)) Filter.atTop (nhds (4 * hHat P)) :=
      h1.const_mul 4
    have h3 : (fun n : ℕ ↦ 4 * seq P (n + 1)) = seq (2 • P) := by
      funext n
      simp only [seq, pow_succ]
      rw [mul_smul]
      ring
    rw [h3] at h2
    exact tendsto_nhds_unique (htend (2 • P)) h2
  have htors : ∀ P : A, (∃ m : ℕ, 0 < m ∧ m • P = 0) → hHat P = 0 := fun P ⟨m, hm, hmp⟩ ↦ by
    have hbound : ∃ B : ℝ, ∀ n : ℕ, |h ((2 ^ n) • P)| ≤ B := by
      refine ⟨∑ k ∈ Finset.range m, |h (k • P)|, fun n ↦ ?_⟩
      have hmod : (2 ^ n) • P = (2 ^ n % m) • P := by
        have hdiv := Nat.div_add_mod (2 ^ n) m
        calc (2 ^ n) • P = (m * (2 ^ n / m) + 2 ^ n % m) • P := by rw [hdiv]
          _ = (2 ^ n / m) • (m • P) + (2 ^ n % m) • P := by rw [add_smul, mul_comm m, mul_smul]
          _ = (2 ^ n % m) • P := by rw [hmp, smul_zero, zero_add]
      rw [hmod]
      exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (h (k • P)))
        (Finset.mem_range.mpr (Nat.mod_lt _ hm))
    obtain ⟨B, hB⟩ := hbound
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
    have hzero : Filter.Tendsto (seq P) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * B) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        simp only [seq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n)]
        exact mul_le_mul_of_nonneg_left (hB n) (by positivity)
      · have hg0 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have := (hg0.const_mul (1 / 3 : ℝ)).mul_const B
        simpa using this
    exact tendsto_nhds_unique (htend P) hzero
  have huniq : ∀ f : A → ℝ, (∀ P : A, f (2 • P) = 4 * f P) →
      (∃ M : ℝ, ∀ P : A, |f P - (1 / 3 : ℝ) * h P| ≤ M) → f = hHat := fun f hf ⟨M, hM⟩ ↦ by
    funext P
    have hiter : ∀ n : ℕ, f ((2 ^ n) • P) = (4 : ℝ) ^ n * f P := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_smul, hf, ih, pow_succ']
        ring
    have hdiff_le : ∀ n : ℕ, |f P - hHat P| ≤ (M + C / 9) * (4 : ℝ)⁻¹ ^ n := fun n ↦ by
      have hhat_iter : hHat ((2 ^ n) • P) = (4 : ℝ) ^ n * hHat P := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_smul, hscale, ih, pow_succ']
          ring
      have htri : |f ((2 ^ n) • P) - hHat ((2 ^ n) • P)| ≤ M + C / 9 := by
        calc |f ((2 ^ n) • P) - hHat ((2 ^ n) • P)|
            = |(f ((2 ^ n) • P) - (1 / 3 : ℝ) * h ((2 ^ n) • P)) -
                (hHat ((2 ^ n) • P) - (1 / 3 : ℝ) * h ((2 ^ n) • P))| := by ring_nf
          _ ≤ |f ((2 ^ n) • P) - (1 / 3 : ℝ) * h ((2 ^ n) • P)| +
              |hHat ((2 ^ n) • P) - (1 / 3 : ℝ) * h ((2 ^ n) • P)| := abs_sub _ _
          _ ≤ M + C / 9 := add_le_add (hM _) (happrox _)
      rw [hiter n, hhat_iter, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)] at htri
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      calc |f P - hHat P|
          = (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ n * |f P - hHat P|) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (4 : ℝ)⁻¹ ^ n * (M + C / 9) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (M + C / 9) * (4 : ℝ)⁻¹ ^ n := by ring
    have hg0 : Filter.Tendsto (fun n : ℕ ↦ (M + C / 9) * (4 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (M + C / 9)
    have hle0 : |f P - hHat P| ≤ 0 := ge_of_tendsto' hg0 hdiff_le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  exact ⟨hHat, htend, happrox, hscale, htors, huniq⟩
