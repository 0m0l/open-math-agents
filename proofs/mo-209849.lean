import OMAStatements.S_mo_209849

open OMA.S_mo_209849 MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_209849

lemma build (p K t : ℝ) (hp : 0 < p) (hK : 0 < K) (ht : 0 ≤ t) :
    ∃ (n : ℕ) (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin (n + 1) → Ω → ℝ),
      (∀ i, MomentBounded p K μ (X i)) ∧ μ (deviationEvent μ X t) = 1 := by
  classical
  let A : ℝ := 2 * (t + 1)
  have hA : 0 < A := by dsimp [A]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (A ^ p / K)
  let q : ℕ := n + 2
  let Ω := Fin q × Bool
  let c : ℝ≥0∞ := ((q : ℝ≥0∞) * 2)⁻¹
  let μ : Measure Ω := c • Measure.count
  have hq : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have hcard : (Measure.count : Measure Ω) Set.univ = (q : ℝ≥0∞) * 2 := by
    simp [Ω, ENat.card_eq_coe_fintype_card, Fintype.card_prod]
  letI : IsProbabilityMeasure μ := ⟨by
    change c * (Measure.count : Measure Ω) Set.univ = 1
    rw [hcard]
    exact ENNReal.inv_mul_cancel (by dsimp [q]; positivity)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) ENNReal.ofNat_ne_top)⟩
  have integral_uniform (f : Ω → ℝ) :
      (∫ w, f w ∂μ) = ((q : ℝ) * 2)⁻¹ * ∑ j : Fin q, (f (j, true) + f (j, false)) := by
    rw [integral_smul_measure, integral_count, Fintype.sum_prod_type]
    simp [c, Fintype.sum_bool, smul_eq_mul]
  let X : Fin q → Ω → ℝ := fun i w =>
    if w.1 = i then (if w.2 then A else -A) else 0
  refine ⟨n + 1, Ω, inferInstance, μ, inferInstance, X, ?_, ?_⟩
  · intro i
    have hm : Measurable (X i) := measurable_of_countable _
    refine ⟨hm, MemLp.of_bound hm.aestronglyMeasurable A (ae_of_all _ ?_), ?_, ?_⟩
    · intro w
      rcases w with ⟨j, b⟩
      cases b <;> by_cases h : j = i <;> simp [X, h, abs_of_pos hA, hA.le]
    · rw [integral_uniform]
      simp only [X, if_true, Bool.false_eq_true, if_false]
      have h (j : Fin q) : (if j = i then A else 0) + (if j = i then -A else 0) = 0 := by
        split <;> simp_all
      simp [h]
    · rw [integral_uniform]
      have h (j : Fin q) :
          |X i (j, true)| ^ p + |X i (j, false)| ^ p =
            if j = i then A ^ p + A ^ p else 0 := by
        by_cases hj : j = i <;> simp [X, hj, abs_of_pos hA, Real.zero_rpow hp.ne']
      simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hlt : A ^ p < (q : ℝ) * K := by
        have hn' := (div_lt_iff₀ hK).mp hn
        have hle : (n : ℝ) ≤ q := by dsimp [q]; push_cast; linarith
        exact hn'.trans_le (mul_le_mul_of_nonneg_right hle hK.le)
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  · have hmax (w : Ω) : familyMax X w = if w.2 then A else 0 := by
      rcases w with ⟨j, b⟩
      change (Finset.univ.sup' Finset.univ_nonempty fun i => X i (j, b)) =
        (if b then A else 0)
      cases b
      · change _ = 0
        apply le_antisymm
        · apply Finset.sup'_le
          intro i _
          by_cases h : j = i <;> simp [X, h, hA.le]
        · obtain ⟨i, hi⟩ := exists_ne j
          have hi' : j ≠ i := Ne.symm hi
          simpa only [X, hi', if_false] using
            (Finset.le_sup' (s := Finset.univ) (f := fun i => X i (j, false))
              (Finset.mem_univ i))
      · change _ = A
        apply le_antisymm
        · apply Finset.sup'_le
          intro i _
          by_cases h : j = i <;> simp [X, h, hA.le]
        · simpa only [X, if_true] using
            (Finset.le_sup' (s := Finset.univ) (f := fun i => X i (j, true))
              (Finset.mem_univ j))
    have hmean : (∫ w, familyMax X w ∂μ) = A / 2 := by
      rw [integral_uniform]
      simp only [hmax, if_true, Bool.false_eq_true, if_false, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hevent : deviationEvent μ X t = Set.univ := by
      apply Set.eq_univ_of_forall
      intro w
      change t < |familyMax X w - (∫ x, familyMax X x ∂μ)|
      rw [hmean, hmax]
      rcases w with ⟨j, b⟩
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
      · rw [abs_of_nonpos (by linarith)]; dsimp [A]; linarith
      · rw [abs_of_nonneg (by linarith)]; dsimp [A]; linarith
    rw [hevent, measure_univ]

end OMA.P_mo_209849

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  refine ⟨fun p hp K hK t ht => OMA.P_mo_209849.build p K t hp hK ht, ?_⟩
  intro p hp K hK C α hα h
  let B : ℝ := max C 0 + 1
  let t : ℝ := B ^ α⁻¹
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right C (0 : ℝ)]
  have ht : 0 < t := Real.rpow_pos_of_pos hB _
  have hpow : t ^ α = B := by
    dsimp [t]
    rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  obtain ⟨n, Ω, m, μ, hμ, X, hX, hdev⟩ := OMA.P_mo_209849.build p K t hp hK ht.le
  have hv := h n Ω m μ hμ X hX t ht
  rw [hdev, ENNReal.toReal_one] at hv
  have hv' := hv.trans (min_le_left _ _)
  rw [Real.rpow_neg ht.le, hpow, ← div_eq_mul_inv] at hv'
  have hCB : C < B := by dsimp [B]; linarith [le_max_left C (0 : ℝ)]
  exact (not_le_of_gt ((div_lt_iff₀ hB).2 (by simpa using hCB))) hv'
