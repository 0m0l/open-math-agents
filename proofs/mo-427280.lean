import OMAStatements.S_mo_427280
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

private lemma ceil_div_eq_iff (d : ℕ) (hd : 1 ≤ d) (n c : ℤ) :
    ⌈(n : ℚ) / (d : ℚ)⌉ = c ↔ (c - 1) * (d : ℤ) < n ∧ n ≤ c * (d : ℤ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [Int.ceil_eq_iff, lt_div_iff₀ hdq, div_le_iff₀ hdq]
  norm_cast

theorem OMA.solution : type_of% @OMA.S_mo_427280.main := by
  intro dimFix
  have hceil_step : ∀ (d : ℕ) (n : ℤ), 1 ≤ d →
      ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ =
        if (d : ℤ) ∣ n then ⌈(n : ℚ) / (d : ℚ)⌉ + 1 else ⌈(n : ℚ) / (d : ℚ)⌉ := by
    intro d n hd
    set c : ℤ := ⌈(n : ℚ) / (d : ℚ)⌉ with hc_def
    have hc := (ceil_div_eq_iff d hd n c).mp rfl
    split_ifs with hdvd
    · rcases hdvd with ⟨q, rfl⟩
      have hq : c = q := by
        have h1 : (c - 1) * (d : ℤ) < (d : ℤ) * q := hc.1
        have h2 : (d : ℤ) * q ≤ c * (d : ℤ) := hc.2
        have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
        nlinarith
      rw [hq, ceil_div_eq_iff d hd]
      have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
      constructor <;> nlinarith
    · rw [ceil_div_eq_iff d hd]
      have hlt : n < c * (d : ℤ) := by
        refine lt_of_le_of_ne hc.2 ?_
        intro heq
        exact hdvd ⟨c, by rw [heq, mul_comm]⟩
      constructor <;> omega
  have h1 : ∀ (d : ℕ) (n : ℤ), 1 ≤ d →
      2 * ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ - dimFix d n = 2 * ⌈(n : ℚ) / (d : ℚ)⌉ := by
    intro d n hd
    rw [hceil_step d n hd]
    dsimp only [dimFix]
    split_ifs <;> omega
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro d n hd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := h1 d (n : ℤ) hd
      have hcast : ((n + 1 : ℕ) : ℚ) = (((n : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
      rw [hcast]
      rw [Int.cast_natCast] at hstep
      omega
  · intro d n hd hndvd
    rw [hceil_step d n (by omega), if_neg hndvd]
    omega
  · intro d m k n hd hdm
    rcases hdm with ⟨q, rfl⟩
    have hdiv : d * q / d = q := Nat.mul_div_cancel_left q (by omega)
    rw [hdiv]
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : ((n + k * ((d * q : ℕ) : ℤ) : ℤ) : ℚ) / (d : ℚ) =
        (n : ℚ) / (d : ℚ) + ((k * (q : ℤ) : ℤ) : ℚ) := by
      push_cast
      field_simp [hd_ne]
    rw [hrat, Int.ceil_add_intCast]
    ring
