import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1

open Filter Real
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1.H2 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (30 : ℝ)] with N hlog
  dsimp at hlog
  intro c
  let a := ⌈8 * Real.log (N : ℝ)⌉₊
  let b := ⌈2 * Real.log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊
  have hb_pow : Real.log (N : ℝ) ^ (1 + (1 : ℝ)) = Real.log (N : ℝ) ^ 2 := by
    rw [show (1 + (1 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
  have ha_pos : 0 < a := Nat.ceil_pos.mpr (by linarith)
  have hb_pos : 0 < b := Nat.ceil_pos.mpr (by rw [hb_pow]; positivity)
  have ha_le : (a : ℝ) ≤ 8 * Real.log (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hb_le : (b : ℝ) ≤ 2 * Real.log (N : ℝ) ^ 2 + 1 := by
    change (⌈2 * Real.log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊ : ℝ) ≤ 2 * Real.log (N : ℝ) ^ 2 + 1
    rw [hb_pow]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have ha9 : (a : ℝ) ≤ 9 * Real.log (N : ℝ) := by linarith
  have hb3 : (b : ℝ) ≤ 3 * Real.log (N : ℝ) ^ 2 := by
    have hL2 : 1 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
    linarith
  have hm : (a : ℝ) * (b : ℝ) ≤ (9 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ) ^ 2) :=
    mul_le_mul ha9 hb3 (by positivity) (by positivity)
  have hab : ((a * b : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ 4 := by
    push_cast
    calc
      (a : ℝ) * (b : ℝ) ≤ (9 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ) ^ 2) := hm
      _ = 27 * Real.log (N : ℝ) ^ 3 := by ring
      _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) ^ 3 := by gcongr; linarith
      _ = Real.log (N : ℝ) ^ 4 := by ring
  have hsum : (Finset.Icc 1 N).card =
      ∑ k : Fin a × Fin b, ((Finset.Icc 1 N).filter fun x => c x = k).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.Icc 1 N) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _
  have hk : ∃ k : Fin a × Fin b,
      N ≤ (a * b) * ((Finset.Icc 1 N).filter fun x => c x = k).card := by
    by_contra h
    push Not at h
    have : Nonempty (Fin a × Fin b) := ⟨(⟨0, ha_pos⟩, ⟨0, hb_pos⟩)⟩
    have hlt : ∑ k : Fin a × Fin b, (a * b) * ((Finset.Icc 1 N).filter fun x => c x = k).card <
        ∑ _k : Fin a × Fin b, N :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => h k
    have hmul : ∑ k : Fin a × Fin b, (a * b) * ((Finset.Icc 1 N).filter fun x => c x = k).card =
        (a * b) * N := by
      rw [← Finset.mul_sum, ← hsum, Nat.card_Icc, Nat.add_sub_cancel]
    have hconst : ∑ _k : Fin a × Fin b, N = (a * b) * N := by simp
    rw [hmul, hconst] at hlt
    omega
  obtain ⟨k, hk⟩ := hk
  refine ⟨(Finset.Icc 1 N).filter fun x => c x = k, Finset.filter_subset _ _, ?_, ?_⟩
  · have hk' : (N : ℝ) ≤ ((a * b : ℕ) : ℝ) *
        (((Finset.Icc 1 N).filter fun x => c x = k).card : ℝ) := by exact_mod_cast hk
    rw [mul_comm] at hk'
    exact hk'.trans (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
