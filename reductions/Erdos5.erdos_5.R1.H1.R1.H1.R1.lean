import OMAReductions.R_Erdos5_erdos_5_R1_H1_R1

/-!
Merikoski's four-point theorem covers all unit windows starting below 1/2.
Reference: J. Merikoski, Limit points of normalized prime gaps, Theorem 1.
Credit: @vubui
-/

open Filter Set

namespace OMA.R_Erdos5_erdos_5_R1_H1_R1_H1_R1

/-- The four-point difference property for limit points of normalized prime gaps. -/
def H1 : Prop := ∀ β : Fin 4 → ℝ, Monotone β →
  ∃ i j, i < j ∧ β j - β i ∈ Erdos5.limitPointSet

/-- Recurrence in the remaining unit windows. -/
def H2 : Prop := ∀ x : ℝ, 1 / 2 ≤ x →
  ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ∈ Icc x (x + 1)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_R1_H1_R1.H1 := by
  intro fourPoint largeWindow x hx
  by_cases hlarge : 1 / 2 ≤ x
  · exact largeWindow x hlarge
  have hwidth : x < (x + 1) / 3 := by linarith
  obtain ⟨t, hxt, ht⟩ := exists_between hwidth
  have ht0 : 0 ≤ t := hx.trans hxt.le
  let β (i : Fin 4) : ℝ := (i.val : ℝ) * t
  have hβ : Monotone β := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ht0
  obtain ⟨i, j, hij, hcluster⟩ := fourPoint β hβ
  have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hinside : β j - β i ∈ Ioo x (x + 1) := by
    dsimp [β]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hstep ht0]
    · linarith [mul_le_mul_of_nonneg_right hj ht0, mul_nonneg hi ht0]
  have hf := mapClusterPt_iff_frequently.mp hcluster _ (isOpen_Ioo.mem_nhds hinside)
  exact hf.mono fun _ h => ⟨h.1.le, h.2.le⟩

end OMA.R_Erdos5_erdos_5_R1_H1_R1_H1_R1
