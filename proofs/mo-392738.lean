import OMAStatements.S_mo_392738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392738.main := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), b t = 1 := by
    intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  let G : ℝ → ℕ := fun ε => ⌊1 / ε⌋₊
  let U : Set ℂ := {1}ᶜ
  let f : ℂ → ℂ := fun z => (1 - z)⁻¹
  refine ⟨b, G, fun _ => 1, U, f, 2, b.contDiff, b.hasCompactSupport,
    fun t => ⟨b.nonneg, b.le_one⟩, hb0, fun ε _ => rfl, ?_, isOpen_compl_singleton, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [G, one_div]
    exact tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  · apply isConnected_compl_singleton_of_one_lt_rank
    rw [Complex.rank_real_complex]
    norm_num
  · intro z hz hz1
    rw [Set.mem_singleton_iff] at hz1
    rw [hz1, norm_one] at hz
    exact lt_irrefl _ hz
  · intro z hz
    have : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    exact (analyticAt_const.sub analyticAt_id).inv this
  · intro z hz
    simp only [one_mul, f]
    exact hasSum_geometric_of_norm_lt_one hz
  · show (2 : ℂ) ∉ ({1} : Set ℂ)
    rw [Set.mem_singleton_iff]
    norm_num
  · simp
  · intro h
    have hf : f 2 = -1 := by simp [f]; norm_num
    rw [hf] at h
    have hre := (Complex.continuous_re.tendsto _).comp h
    have hge : ∀ ε : ℝ, 1 ≤ (∑ n ∈ Finset.range (G ε + 1),
        ((b (ε * (n : ℝ)) : ℂ) * 1 * (2 : ℂ) ^ n)).re := by
      intro ε
      have hterm : ∀ n : ℕ, ((b (ε * (n : ℝ)) : ℂ) * 1 * (2 : ℂ) ^ n) =
          ((b (ε * (n : ℝ)) * 2 ^ n : ℝ) : ℂ) := by
        intro n; push_cast; ring
      simp only [hterm]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
      have h0 : b (ε * ((0 : ℕ) : ℝ)) * 2 ^ (0 : ℕ) = 1 := by
        simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one]
        exact hb0 0 ⟨le_rfl, by norm_num⟩
      calc (1 : ℝ) = b (ε * ((0 : ℕ) : ℝ)) * 2 ^ (0 : ℕ) := h0.symm
        _ ≤ ∑ n ∈ Finset.range (G ε + 1), b (ε * (n : ℝ)) * 2 ^ n := by
          apply Finset.single_le_sum (f := fun n : ℕ => b (ε * (n : ℝ)) * 2 ^ n)
            (fun n _ => mul_nonneg b.nonneg (by positivity))
          simp
    have := ge_of_tendsto hre (Filter.Eventually.of_forall hge)
    simp at this
    norm_num at this
