import OMAReductions.R_mo_400861_R1_H2_R1

open MeasureTheory Set

theorem OMA.solution : OMA.R_mo_400861_R1_H2_R1.H1 := by
  intro opt hopt
  let ν : Measure ℝ := ProbabilityTheory.cond volume (Icc (-1) 1)
  let ρ : Measure (Fin 2 → ℝ) := Measure.pi fun _ => ν
  let μ : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun _ => ρ
  have hv : (volume : Measure ℝ) (Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    have : (1 : ℝ) - (-1) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, ENNReal.ofReal_natCast]; simp
  have hν : ∀ t, MeasurableSet t → ν t = 2⁻¹ * volume (t ∩ Icc (-1 : ℝ) 1) := by
    intro t ht
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, hv, Set.inter_comm]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν univ MeasurableSet.univ, univ_inter, hv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  let P : Set ℝ := Ioo (1 / 2 : ℝ) 1
  let N : Set ℝ := Ioo (-1 / 2 : ℝ) 0
  have hpos : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b) := by
    intro a b ha hab hb
    rw [hν _ measurableSet_Ioo,
      inter_eq_self_of_subset_left (by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp))
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hP : 0 < ν P := hpos _ _ (by norm_num) (by norm_num) (by norm_num)
  have hN : 0 < ν N := hpos _ _ (by norm_num) (by norm_num) (by norm_num)
  let r0 : Set (Fin 2 → ℝ) := univ.pi fun j => if j = 0 then P else N
  let r1 : Set (Fin 2 → ℝ) := univ.pi fun j => if j = 0 then N else P
  let S : Set (Fin 2 → Fin 2 → ℝ) := univ.pi fun i => if i = 0 then r0 else r1
  have hm : ∀ a b : Set ℝ, MeasurableSet a → MeasurableSet b →
      MeasurableSet (univ.pi fun j : Fin 2 => if j = 0 then a else b) := fun a b ha hb =>
    MeasurableSet.univ_pi fun j => by by_cases hj : j = 0 <;> simp [hj, ha, hb]
  have hS_m : MeasurableSet S := MeasurableSet.univ_pi fun i => by
    by_cases hi : i = 0 <;> simp [hi, r0, r1, hm P N measurableSet_Ioo measurableSet_Ioo,
      hm N P measurableSet_Ioo measurableSet_Ioo]
  have hμS : 0 < μ S := by
    have hr : ∀ a b : Set ℝ, 0 < ν a → 0 < ν b →
        0 < ρ (univ.pi fun j : Fin 2 => if j = 0 then a else b) := fun a b ha hb => by
      rw [Measure.pi_pi, Fin.prod_univ_two]
      exact ENNReal.mul_pos (by simpa using ha.ne') (by simpa using hb.ne')
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos (by simpa using (hr P N hP hN).ne') (by simpa using (hr N P hN hP).ne')
  let f : (Fin 2 → Fin 2 → ℝ) → ENNReal := fun A =>
    ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal)
  let g : (Fin 2 → Fin 2 → ℝ) → ENNReal := fun A => 1 + S.indicator 1 A
  have hg : ∀ A, g A ≤ f A := by
    intro A
    obtain ⟨_, hsum, hoptA⟩ := hopt A
    have hsum2 : opt A 0 + opt A 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
    by_cases hA : A ∈ S
    · have h00 : A 0 0 ∈ P := by simpa [S, r0] using hA 0 (mem_univ 0) 0 (mem_univ 0)
      have h01 : A 0 1 ∈ N := by simpa [S, r0] using hA 0 (mem_univ 0) 1 (mem_univ 1)
      have h10 : A 1 0 ∈ N := by simpa [S, r1] using hA 1 (mem_univ 1) 0 (mem_univ 0)
      have h11 : A 1 1 ∈ P := by simpa [S, r1] using hA 1 (mem_univ 1) 1 (mem_univ 1)
      obtain ⟨y, hy0, hys, hle⟩ := hoptA (fun _ => 1 / 2) (fun _ => by norm_num)
        (by rw [Fin.sum_univ_two]; norm_num)
      have hys2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hys
      have hvpos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * A i j * y j := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        have hc0 : 0 < A 0 0 + A 1 0 := by linarith [h00.1, h10.1]
        have hc1 : 0 < A 0 1 + A 1 1 := by linarith [h01.1, h11.1]
        have : (1 / 2 : ℝ) * A 0 0 * y 0 + (1 / 2 : ℝ) * A 0 1 * y 1 +
            ((1 / 2 : ℝ) * A 1 0 * y 0 + (1 / 2 : ℝ) * A 1 1 * y 1) =
            (1 / 2 : ℝ) * ((A 0 0 + A 1 0) * y 0 + (A 0 1 + A 1 1) * y 1) := by ring
        rw [this]
        rcases lt_or_ge 0 (y 0) with h | h
        · linarith [mul_pos hc0 h, mul_nonneg hc1.le (hy0 1)]
        · linarith [mul_nonneg hc0.le (hy0 0), mul_pos hc1 (show 0 < y 1 by linarith [hy0 0])]
      have hne : ∀ k : Fin 2, opt A k ≠ 0 := fun k hk => by
        have hbad := hle (fun j => if j = k then 1 else 0)
          (fun j => by by_cases hj : j = k <;> simp [hj])
          (by fin_cases k <;> simp)
        fin_cases k
        · have hk0 : opt A 0 = 0 := hk
          have h1 : opt A 1 = 1 := by linarith [hsum2]
          have hr : ∑ i : Fin 2, ∑ j : Fin 2, opt A i * A i j * (if j = 0 then (1 : ℝ) else 0) =
              A 1 0 := by rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [hk0, h1]
          have hb0 : ∑ i : Fin 2, ∑ j : Fin 2, 1 / 2 * A i j * y j ≤ A 1 0 := by
            simpa [hr, hk0, h1] using hbad
          linarith [h10.2, hb0, hvpos]
        · have hk1 : opt A 1 = 0 := hk
          have h0 : opt A 0 = 1 := by linarith [hsum2]
          have hr : ∑ i : Fin 2, ∑ j : Fin 2, opt A i * A i j * (if j = 1 then (1 : ℝ) else 0) =
              A 0 1 := by rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [hk1, h0]
          have hb1 : ∑ i : Fin 2, ∑ j : Fin 2, 1 / 2 * A i j * y j ≤ A 0 1 := by
            simpa [hr, hk1, h0] using hbad
          linarith [h01.2, hb1, hvpos]
      have hfilt : (Finset.univ.filter fun i : Fin 2 => opt A i ≠ 0) = Finset.univ := by
        ext i; fin_cases i <;> simp [hne]
      dsimp only [g, f]
      rw [Set.indicator_of_mem hA, Pi.one_apply, hfilt, Finset.card_univ, Fintype.card_fin]; norm_num
    · dsimp only [g, f]
      rw [Set.indicator_of_notMem hA, add_zero]
      have hne : (Finset.univ.filter fun i : Fin 2 => opt A i ≠ 0).Nonempty := by
        by_cases h0 : opt A 0 = 0
        · exact ⟨1, by simp [show opt A 1 ≠ 0 by intro h1; linarith [hsum2]]⟩
        · exact ⟨0, by simp [h0]⟩
      exact_mod_cast Finset.one_le_card.mpr hne
  have h1 : (2 : ENNReal) / 2 = 1 := ENNReal.div_self (by norm_num) (by simp)
  have hlt : (1 : ENNReal) < 1 + μ S := by
    calc (1 : ENNReal) = 1 + 0 := (add_zero 1).symm
      _ < 1 + μ S := ENNReal.add_lt_add_left ENNReal.one_ne_top hμS
  have hint : ∫⁻ A, g A ∂μ = 1 + μ S := by
    change ∫⁻ A, (1 + S.indicator 1 A) ∂μ = 1 + μ S
    rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
      lintegral_indicator_one hS_m, measure_univ]
  exact h1.trans_lt hlt |>.trans_eq hint.symm |>.trans_le (lintegral_mono hg)
