import OMAStatements.S_mo_313423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313423.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Functional equation reflection involution and central line
    intro i s
    exact ⟨by ring, by simp; constructor <;> intro h <;> linarith⟩
  · -- 2. Even/odd weight points and unique near-central integer s = k + 1
    intro k
    refine ⟨by push_cast; ring, by push_cast; ring, fun m hlo hhi ↦ ?_⟩
    have h1 : (2 * k + 1 : ℤ) < 2 * m := by
      have : ((2 * k + 1 : ℤ) : ℚ) < (2 * m : ℚ) := by push_cast at hlo ⊢; linarith
      exact_mod_cast this
    have h2 : m ≤ (k : ℤ) + 1 := by exact_mod_cast hhi
    omega
  · -- 3. Absolute convergence beyond s = i/2 + 1 under Deligne purity
    intro i s α hs hbd
    have hexp : 1 < s - (i : ℝ) / 2 := by linarith
    have hmaj : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (s - (i : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hexp
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_ hmaj
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hspos : 0 < s := by
        have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      rw [Nat.cast_zero, Real.zero_rpow (by linarith : -s ≠ 0), mul_zero]
      exact inv_nonneg.mpr (Real.rpow_nonneg le_rfl _)
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      calc ‖α n‖ * (n : ℝ) ^ (-s)
          ≤ (n : ℝ) ^ ((i : ℝ) / 2) * (n : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right (hbd n hn1) (Real.rpow_nonneg hnpos.le _)
        _ = (n : ℝ) ^ ((i : ℝ) / 2 + -s) := (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ (-(s - (i : ℝ) / 2)) := by congr 1; ring
        _ = ((n : ℝ) ^ (s - (i : ℝ) / 2))⁻¹ := Real.rpow_neg hnpos.le _
  · -- 4. Tate twist functional-equation shift
    intro i k s; ring
  · -- 5. Meromorphic order additivity (pole order = Tate cycle rank)
    intro f g s₀ hf hg hfn hgn
    exact meromorphicOrderAt_mul hf hg
