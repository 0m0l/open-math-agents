import OMAStatements.S_mo_337273

open OMA.S_mo_337273

namespace OMA.P_mo_337273

lemma int_sq_bound (z : ℤ) (hz : z ≠ 0) : 1 ≤ (z : ℝ) ^ 2 := by
  rw [one_le_sq_iff_one_le_abs]
  have hz' : 1 ≤ |z| := by
    have hp := le_abs_self z
    have hn := neg_le_abs z
    omega
  exact_mod_cast hz'

end OMA.P_mo_337273

open OMA.P_mo_337273

theorem OMA.solution : type_of% @OMA.S_mo_337273.main := by
  intro N hN
  let i : Fin N := ⟨0, hN⟩
  constructor
  · intro ε hε hε₁
    constructor
    · intro k hk
      obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
        by_contra! h
        exact hk (funext h)
      have h_inv : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
      change 1 ≤ (k i : ℝ) ^ 2 +
        ε⁻¹ ^ 2 * ∑ l ∈ Finset.univ.erase i, (k l : ℝ) ^ 2
      by_cases hji : j = i
      · subst j
        have hsum : 0 ≤ ∑ l ∈ Finset.univ.erase i, (k l : ℝ) ^ 2 :=
          Finset.sum_nonneg (fun l _ => sq_nonneg (k l : ℝ))
        exact (int_sq_bound (k i) hj).trans
          (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε⁻¹) hsum))
      · have hmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hsum : 1 ≤ ∑ l ∈ Finset.univ.erase i, (k l : ℝ) ^ 2 :=
          (int_sq_bound (k j) hj).trans
            (Finset.single_le_sum (fun l _ => sq_nonneg (k l : ℝ)) hmem)
        have hmul : 1 ≤ ε⁻¹ ^ 2 * ∑ l ∈ Finset.univ.erase i, (k l : ℝ) ^ 2 := by
          simpa using mul_le_mul h_inv hsum (by norm_num : (0 : ℝ) ≤ 1)
            (sq_nonneg ε⁻¹)
        linarith [sq_nonneg (k i : ℝ)]
    · let k : Fin N → ℤ := fun j => if j = i then 1 else 0
      have ki : k i = 1 := by simp [k]
      refine ⟨k, ?_, ?_⟩
      · intro heq
        have h := congrFun heq i
        norm_num [ki] at h
      · change (k i : ℝ) ^ 2 +
          ε⁻¹ ^ 2 * ∑ l ∈ Finset.univ.erase i, (k l : ℝ) ^ 2 = 1
        have hs : ∑ l ∈ Finset.univ.erase i, (k l : ℝ) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          simp [k, (Finset.mem_erase.mp hl).1]
        norm_num [ki, hs]
  · have hsmall : ∀ c : ℝ, Real.pi ^ 2 < c →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ torusDiamSq N ε < c := by
      intro c hc
      let a : ℝ := Real.pi ^ 2 * ((N - 1 : ℕ) : ℝ)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have ha₁ : 0 < a + 1 := by linarith
      let ε := min (1 : ℝ) ((c - Real.pi ^ 2) / (a + 1))
      have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hc) ha₁)
      have hε₁ : ε ≤ 1 := min_le_left _ _
      have hbound : ε * (a + 1) ≤ c - Real.pi ^ 2 :=
        (le_div_iff₀ ha₁).1 (min_le_right _ _)
      have hsq : ε ^ 2 ≤ ε := by
        nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
      refine ⟨ε, hε, hε₁, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hsq ha
      have heq : torusDiamSq N ε = Real.pi ^ 2 + a * ε ^ 2 := by
        unfold torusDiamSq a
        ring
      rw [heq]
      linarith [show ε * (a + 1) = a * ε + ε by ring]
    refine ⟨hsmall, ?_⟩
    intro c hc
    by_contra! h
    obtain ⟨ε, hε, hε₁, hlt⟩ := hsmall c h
    have hp := Real.pi_pos
    have hd : 0 < torusDiamSq N ε := by unfold torusDiamSq; positivity
    exact (not_le_of_gt hlt) ((div_le_one₀ hd).1 (hc ε hε hε₁))
