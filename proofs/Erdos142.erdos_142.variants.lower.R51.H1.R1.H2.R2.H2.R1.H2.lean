import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset Filter Real

-- The two palettes have product at most 27 (log N)^3. Count the
-- fibres over the colours actually used and take a largest one.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1.H2 := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 27), eventually_ge_atTop 1] with N h hN
  intro c
  let L := log (N : ℝ)
  change 27 ≤ L at h
  have hL : 1 ≤ L := by linarith
  have hL0 := zero_le_one.trans hL
  let U := Icc 1 N
  let T := U.image c
  let F := fun j => U.filter fun i => c i = j
  have hn : T.Nonempty := ⟨c 1, mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,hN⟩)⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image T (fun j => (F j).card) hn
  have hcount : N ≤ (F j).card * T.card := by
    have hm : ∀ i ∈ U, c i ∈ T := fun _ hi => mem_image_of_mem _ hi
    have hs : ∑ l ∈ T, (F l).card = U.card :=
      (sum_card_fiberwise_eq_card_filter U T c).trans
        (congrArg Finset.card (filter_true_of_mem hm))
    calc
      N = U.card := by simp [U, Nat.card_Icc]
      _ = ∑ l ∈ T, (F l).card := hs.symm
      _ ≤ ∑ _l ∈ T, (F j).card := sum_le_sum hmax
      _ = _ := by simp [mul_comm]
  have hpalette : (T.card : ℝ) ≤ L ^ 4 := by
    have hc : T.card ≤ ⌈8 * L⌉₊ * ⌈2 * L ^ (1 + (1 : ℝ))⌉₊ := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using T.card_le_univ
    conv at hc => rhs; rw [show (1 + (1 : ℝ)) = 2 by norm_num, Real.rpow_two]
    have ha : (↑⌈8 * L⌉₊ : ℝ) ≤ 9 * L := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * L)]
    have hb : (↑⌈2 * L ^ 2⌉₊ : ℝ) ≤ 3 * L ^ 2 := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L ^ 2), one_le_pow₀ hL (n := 2)]
    calc
      _ ≤ (↑⌈8 * L⌉₊ : ℝ) * ↑⌈2 * L ^ 2⌉₊ := by exact_mod_cast hc
      _ ≤ (9 * L) * (3 * L ^ 2) := mul_le_mul ha hb (by positivity) (by positivity)
      _ = 27 * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  refine ⟨F j, filter_subset _ _, ?_, ?_⟩
  · exact (show (N : ℝ) ≤ (F j).card * (T.card : ℝ) by exact_mod_cast hcount).trans
      (mul_le_mul_of_nonneg_left hpalette (by positivity))
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
