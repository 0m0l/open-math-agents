import OMAStatements.S_mo_424726

/-!
Proof for MathOverflow 424726: `r ↦ (n ↦ ⌊r * n⌋₊)` is strictly order-preserving with
respect to eventual dominance on `ℕ → ℕ`, and hence injective on `ℝ_{≥ 0}`.
Credit: @yhay81
-/

open OMA.S_mo_424726 in
theorem OMA.solution : type_of% @OMA.S_mo_424726.main := by
  have hmono : ∀ r s : ℝ, 0 ≤ r → r < s → EventuallyLt (beattyFn r) (beattyFn s) := by
    intro r s hr hrs
    have hdiff : 0 < s - r := sub_pos.mpr hrs
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - r))
    refine ⟨N, fun n hn => ?_⟩
    have hn_real : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    have h1 : 1 / (s - r) < (n : ℝ) := hN.trans hn_real
    have hmul : 1 < (s - r) * (n : ℝ) := by
      have := (div_lt_iff₀ hdiff).mp h1
      linarith
    have hrn_nonneg : 0 ≤ r * (n : ℝ) := mul_nonneg hr (Nat.cast_nonneg n)
    have hfloor_r : (⌊r * (n : ℝ)⌋₊ : ℝ) ≤ r * (n : ℝ) := Nat.floor_le hrn_nonneg
    have hfloor_s : s * (n : ℝ) < (⌊s * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s * (n : ℝ))
    have hlt : (⌊r * (n : ℝ)⌋₊ : ℝ) < (⌊s * (n : ℝ)⌋₊ : ℝ) := by nlinarith
    exact Nat.cast_lt.mp hlt
  refine ⟨hmono, fun r s hr hs heq => ?_⟩
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · obtain ⟨N, hN⟩ := hmono r s hr hlt
    have h := hN (N + 1) (Nat.lt_succ_self N)
    rw [heq] at h
    exact absurd h (lt_irrefl _)
  · rfl
  · obtain ⟨N, hN⟩ := hmono s r hs hgt
    have h := hN (N + 1) (Nat.lt_succ_self N)
    rw [heq] at h
    exact absurd h (lt_irrefl _)
