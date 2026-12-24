import OMAStatements.S_mo_181861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181861.main := by
  intro q hq0 hq1
  have hpoch : ∀ n : ℕ, 0 < OMA.S_mo_181861.qPochhammer q n := by
    intro n
    unfold OMA.S_mo_181861.qPochhammer
    apply Finset.prod_pos
    intro k _
    have hpow : q ^ (k + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (Nat.succ_ne_zero k)
    linarith
  have hdiff : ∀ N : ℕ,
      OMA.S_mo_181861.rogersRamanujanG q N - OMA.S_mo_181861.rogersRamanujanH q N =
        ∑ n ∈ Finset.range N, q ^ ((n + 1) ^ 2) / OMA.S_mo_181861.qPochhammer q n := by
    intro N
    unfold OMA.S_mo_181861.rogersRamanujanG OMA.S_mo_181861.rogersRamanujanH
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [Nat.zero_pow (by decide : 0 < 2), add_zero, sub_self, add_zero]
    apply Finset.sum_congr rfl
    intro n _
    have hstep : OMA.S_mo_181861.qPochhammer q (n + 1) =
        OMA.S_mo_181861.qPochhammer q n * (1 - q ^ (n + 1)) := by
      unfold OMA.S_mo_181861.qPochhammer
      exact Finset.prod_range_succ (fun k => 1 - q ^ (k + 1)) n
    have h1q : 1 - q ^ (n + 1) ≠ 0 := by
      have hpow : q ^ (n + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (Nat.succ_ne_zero n)
      linarith
    have hp : OMA.S_mo_181861.qPochhammer q n ≠ 0 := ne_of_gt (hpoch n)
    rw [hstep, ← sub_div, pow_add]
    have hnum : q ^ ((n + 1) ^ 2) - q ^ ((n + 1) ^ 2) * q ^ (n + 1) =
        q ^ ((n + 1) ^ 2) * (1 - q ^ (n + 1)) := by ring
    rw [hnum]
    field_simp [hp, h1q]
  refine ⟨hpoch, hdiff, ?_⟩
  intro N hN
  have hpos : 0 < ∑ n ∈ Finset.range N, q ^ ((n + 1) ^ 2) / OMA.S_mo_181861.qPochhammer q n := by
    apply Finset.sum_pos
    · intro n _
      exact div_pos (pow_pos hq0 _) (hpoch n)
    · exact Finset.nonempty_range_iff.mpr (by omega)
  linarith [hdiff N]
