import OMAStatements.S_arxiv_2104_07492
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07492.main := by
  intro ι eigen q n a₀ a heig hanti ⟨c, C, hc, hq⟩
  have ha : ∀ i, a i ≤ a₀ := fun i => by
    have := hanti (Fin.succ_pos i)
    simp only [Fin.cons_succ, Fin.cons_zero] at this
    exact this.le
  have hpow : ∀ i k, eigen k ^ a i ≤ eigen k ^ a₀ := fun i k =>
    Real.rpow_le_rpow_of_exponent_le (heig k) (ha i)
  have hnn : ∀ (b : ℝ) k, 0 ≤ eigen k ^ b := fun b k =>
    Real.rpow_nonneg (by linarith [heig k]) b
  set ε := c / (2 * ((n : ℝ) + 1)) with hε
  have hεpos : 0 < ε := div_pos hc (by positivity)
  have hsum : ∀ k, ∑ i, ε * eigen k ^ a i ≤ c / 2 * eigen k ^ a₀ := by
    intro k
    calc ∑ i, ε * eigen k ^ a i ≤ ∑ _i : Fin (n + 1), ε * eigen k ^ a₀ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpow i k) hεpos.le
      _ = c / 2 * eigen k ^ a₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hε]
          push_cast
          field_simp
  have hsum0 : ∀ k, 0 ≤ ∑ i, ε * eigen k ^ a i := fun k =>
    Finset.sum_nonneg fun i _ => mul_nonneg hεpos.le (hnn _ _)
  have hdiff : ∀ k, 0 ≤ q k ^ 2 - ∑ i, ε * eigen k ^ a i := fun k => by
    have h1 := (hq k).1
    have h2 := hsum k
    have h3 := hnn a₀ k
    nlinarith
  refine ⟨fun k => Real.sqrt (q k ^ 2 - ∑ i, ε * eigen k ^ a i),
    fun i k => Real.sqrt (ε * eigen k ^ a i),
    ⟨c / 2, C, by linarith, fun k => ?_⟩, fun i => ⟨ε, ε, hεpos, fun k => ?_⟩, fun k => ?_⟩
  · rw [Real.sq_sqrt (hdiff k)]
    constructor
    · linarith [(hq k).1, hsum k]
    · linarith [(hq k).2, hsum0 k]
  · rw [Real.sq_sqrt (mul_nonneg hεpos.le (hnn _ _))]
    exact ⟨le_rfl, le_rfl⟩
  · rw [Real.sq_sqrt (hdiff k)]
    simp_rw [Real.sq_sqrt (mul_nonneg hεpos.le (hnn _ _))]
    ring
