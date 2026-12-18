import OMAStatements.S_mo_220687
import Mathlib
-- Credit: @pankajarm
namespace OMA.X215w6D

open OMA.S_mo_220687 MeasureTheory

theorem countable_smz (X : Set ℝ) (hX : X.Countable) : IsStrongMeasureZero X := by
  intro f
  by_cases hne : X.Nonempty
  · obtain ⟨e, rfl⟩ := hX.exists_eq_range hne
    have key : ∀ n : ℕ, ∃ q : ℚ, e n - (2 : ℝ) ^ (-(f n : ℤ)) < q ∧ (q : ℝ) < e n := by
      intro n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(f n : ℤ)) := by positivity
      exact exists_rat_btwn (by linarith)
    choose a ha using key
    refine ⟨a, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion.mpr ⟨n, (ha n).2, ?_⟩
    linarith [(ha n).1]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ => 0, by simp [hne]⟩

theorem ofReal_two_zpow (k : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) = 2⁻¹ ^ k := by
  rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]

theorem smz_bound (X : Set ℝ) (hX : IsStrongMeasureZero X) (N : ℕ) :
    volume X ≤ 2 * 2⁻¹ ^ N := by
  obtain ⟨a, ha⟩ := hX (fun n => n + N)
  calc volume X ≤ volume (⋃ n : ℕ, Set.Ioo (a n : ℝ) ((a n : ℝ) + (2 : ℝ) ^ (-((n + N : ℕ) : ℤ)))) :=
        measure_mono ha
    _ ≤ ∑' n : ℕ, volume (Set.Ioo (a n : ℝ) ((a n : ℝ) + (2 : ℝ) ^ (-((n + N : ℕ) : ℤ)))) :=
        measure_iUnion_le _
    _ = ∑' n : ℕ, (2⁻¹ : ENNReal) ^ N * 2⁻¹ ^ n := by
        congr 1
        funext n
        rw [Real.volume_Ioo, add_sub_cancel_left, ofReal_two_zpow, pow_add, mul_comm]
    _ = 2 * 2⁻¹ ^ N := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

theorem smz_null (X : Set ℝ) (hX : IsStrongMeasureZero X) : volume X = 0 := by
  have h : Filter.Tendsto (fun N : ℕ => (2 : ENNReal) * 2⁻¹ ^ N) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ENNReal)) (by norm_num))
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using this
  exact le_antisymm (ge_of_tendsto' h (smz_bound X hX)) (zero_le)

end OMA.X215w6D

theorem OMA.solution : type_of% @OMA.S_mo_220687.main :=
  ⟨OMA.X215w6D.countable_smz, OMA.X215w6D.smz_null⟩
