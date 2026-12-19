import OMAStatements.S_mo_293357
import Mathlib

/-!
C = 5. Write s = a^2 + r with r ≤ 2a and let q be the integer square root of r. Then
T = a^2 + (q+1)^2 is a sum of two squares larger than s, so s' ≤ T, and T - s ≤ 2q + 1.
Since q^4 ≤ (2a)^2 ≤ 4s, q ≤ 2 s^(1/4), and s^(1/4) ≥ 1 gives 2q + 1 ≤ 5 s^(1/4).
-/

theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨5, fun s s' hs _ _ hlt hgap => ?_⟩
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℕ, a ^ 2 ≤ s ∧ s < (a + 1) ^ 2 :=
    ⟨Nat.sqrt s, Nat.sqrt_le' s, Nat.lt_succ_sqrt' s⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha1
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, q ^ 2 ≤ r ∧ r < (q + 1) ^ 2 :=
    ⟨Nat.sqrt r, Nat.sqrt_le' r, Nat.lt_succ_sqrt' r⟩
  have hT : s' ≤ a ^ 2 + (q + 1) ^ 2 := by
    by_contra hc
    exact hgap _ (by linarith) (not_le.1 hc) ⟨a, q + 1, rfl⟩
  have e : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  have h1 : s' - s ≤ 2 * q + 1 := Nat.sub_le_iff_le_add.2 (by linarith)
  have hr2 : r ≤ 2 * a := by nlinarith
  have h2 := Nat.pow_le_pow_left (hq1.trans hr2) 2
  have hq4 : q ^ 4 ≤ 4 * s := by nlinarith
  have hq4' : (q : ℝ) ^ 4 ≤ 4 * (s : ℝ) := by exact_mod_cast hq4
  have h1' : ((s' - s : ℕ) : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast h1
  have hx4 : ((s : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hx1 : 1 ≤ (s : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
  have hq : (q : ℝ) ≤ 2 * (s : ℝ) ^ ((1 : ℝ) / 4) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by linarith) ?_
    rw [mul_pow, hx4]
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  linarith
