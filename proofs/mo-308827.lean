import OMAStatements.S_mo_308827
open OMA.S_mo_308827
open MeasureTheory ProbabilityTheory

lemma squares308827 (n : ℕ) (hn : 0 < n) :
    ¬ ∃ k : ℕ, k ^ 2 = n ^ 2 + 1 := by
  rintro ⟨k, hk⟩
  rcases le_or_gt k n with h | h
  · have hm := Nat.mul_le_mul h h
    simp only [pow_two] at hk
    omega
  · have hs : n + 1 ≤ k := by omega
    have hm := Nat.mul_le_mul hs hs
    nlinarith

lemma divergent308827 : ¬ Summable (fun n : ℕ => (n : ℝ) / ((n : ℝ)^2 + 1)) := by
  intro h
  have hcompare (n : ℕ) : (n : ℝ)⁻¹ / 2 ≤ (n : ℝ) / ((n : ℝ)^2 + 1) := by
    cases n with
    | zero => norm_num
    | succ n =>
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n + 1 by omega)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
      rw [inv_eq_one_div, div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) - 1)]
  have hh : Summable (fun n : ℕ => (n : ℝ)⁻¹ / 2) :=
    h.of_nonneg_of_le (fun n => by positivity) hcompare
  apply Real.not_summable_natCast_inv
  have heq : (fun n : ℕ => ((n : ℝ)⁻¹ / 2) * 2) =
      (fun n : ℕ => (n : ℝ)⁻¹) := by
    funext n
    exact div_mul_cancel₀ _ (by norm_num)
  rw [← heq]
  exact hh.mul_right (2 : ℝ)

lemma bc308827 (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n)) (hi : iIndepSet s μ)
    (ht : ∑' n, μ (s n) = ⊤) : μ (Filter.limsup s Filter.atTop) = 1 := by
  exact measure_limsup_eq_one hs hi ht

lemma ennreal308827 (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ¬ Summable f) : ∑' n, ENNReal.ofReal (f n) = ⊤ := by
  have ht : ¬ (∑' n, ENNReal.ofReal (f n)) < ⊤ := by
    intro ht
    apply hs
    have hh : Summable (fun n => (ENNReal.ofReal (f n)).toReal) := by
      exact ENNReal.summable_toReal (ne_of_lt ht)
    simpa [ENNReal.toReal_ofReal, hf] using hh
  exact top_unique (not_lt.mp ht)

theorem OMA.solution : type_of% @OMA.S_mo_308827.main := by
  refine ⟨squares308827, divergent308827, ?_⟩
  intro Ω _ μ _ s hs hi hp
  apply bc308827 Ω μ s hs hi
  simp only [hp]
  exact ennreal308827 _ (fun n => by positivity) divergent308827
