import OMAStatements.S_mo_444831

-- Problem: mo-444831
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.expapprox444831 (B δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : ℂ, ‖z‖ ≤ B →
      ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)‖ ≤ δ := by
  have h1 := FloorSemiring.tendsto_pow_div_factorial_atTop (max B 0)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (max B 0) ^ n / (n.factorial : ℝ) < δ / 2 :=
    h1.eventually (gt_mem_nhds (by positivity))
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 2 * (max B 0) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h2.and h3)
  refine ⟨N₀, fun N hN z hz => ?_⟩
  obtain ⟨h4, h5⟩ := hN₀ N hN
  have hzB : ‖z‖ ≤ max B 0 := hz.trans (le_max_left _ _)
  have h6 : ‖z‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [norm_nonneg z]
  refine (Complex.exp_bound' h6).trans ?_
  have h7 : ‖z‖ ^ N / (N.factorial : ℝ) ≤ (max B 0) ^ N / (N.factorial : ℝ) := by gcongr
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  intro ι s a r R ε hR hε
  have hA0 : 0 ≤ ∑ i ∈ s, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨N, hN⟩ := OMA.expapprox444831 (R * ∑ i ∈ s, ‖Complex.log (r i : ℂ)‖)
    (ε / ((∑ i ∈ s, |a i|) + 1)) (by positivity)
  refine ⟨N, fun x hx => ?_⟩
  have hNN := hN N le_rfl
  have heval : (OMA.S_mo_444831.approx s a r N).eval (x : ℂ) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / (k.factorial : ℂ) := by
    simp only [OMA.S_mo_444831.approx, OMA.S_mo_444831.term, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, mul_one]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  have hre : ((OMA.S_mo_444831.approx s a r N).eval (x : ℂ)).re =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), a i *
        (∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / (k.factorial : ℂ)).re := by
    rw [heval, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul]
  have hsplit : (∑ i ∈ s, a i * r i ^ x) = (∑ i ∈ s.filter (fun i => r i ≠ 0), a i * r i ^ x) +
      (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 1
    have e : s.filter (fun i => ¬ r i ≠ 0) = s.filter (fun i => r i = 0) := by
      apply Finset.filter_congr
      intro i _
      simp
    rw [e]
    split_ifs with h0
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [h0, Real.rpow_zero, mul_one]
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, Real.zero_rpow h0, mul_zero]
  rw [hsplit, hre, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ s.filter (fun i => r i ≠ 0), (a i * r i ^ x - a i *
        (∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / (k.factorial : ℂ)).re)|
      ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i * r i ^ x - a i *
        (∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / (k.factorial : ℂ)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| * (ε / ((∑ i ∈ s, |a i|) + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_filter.1 hi
        have hri : (r i : ℂ) ≠ 0 := by exact_mod_cast hi'.2
        have hpow : r i ^ x = (Complex.exp (Complex.log (r i : ℂ) * x)).re := by
          rw [Real.rpow_def, Complex.cpow_def_of_ne_zero hri]
        have hz : ‖Complex.log (r i : ℂ) * (x : ℂ)‖ ≤ R * ∑ i ∈ s, ‖Complex.log (r i : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul hx (Finset.single_le_sum (f := fun j => ‖Complex.log (r j : ℂ)‖)
            (fun j _ => norm_nonneg _) hi'.1) (norm_nonneg _) hR
        have hb := hNN _ hz
        rw [← mul_sub, abs_mul, hpow, ← Complex.sub_re]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hb) (abs_nonneg _)
    _ ≤ ∑ i ∈ s, |a i| * (ε / ((∑ i ∈ s, |a i|) + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by positivity)
    _ = (∑ i ∈ s, |a i|) * (ε / ((∑ i ∈ s, |a i|) + 1)) := by rw [← Finset.sum_mul]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
