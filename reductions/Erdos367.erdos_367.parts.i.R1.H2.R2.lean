import OMAReductions.R_Erdos367_erdos_367_parts_i_R1

/-! # A radical bound sufficient for the window estimate in Erdős 367 -/

-- Reduction Erdos367.erdos_367.parts.i.R1.H2.R2 of step Erdos367.erdos_367.parts.i.R1.H2
-- Credit: @para1lel

namespace OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R2

open Asymptotics Filter Erdos367 UniqueFactorizationMonoid

/-- The radical of the falling-factorial polynomial captures all but one power of `n`, up to subpower loss. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
    let F := ∏ m ∈ Finset.Ico n (n+k), m
    (F : ℝ) ≤ ((radical F : ℕ) : ℝ) * (n : ℝ) ^ (1 + e n)

/-- Deterministic control of the full parts by the radical of the whole window. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < n →
    let F := ∏ m ∈ Finset.Ico n (n+k), m
    (∏ m ∈ Finset.Ico n (n+k), B 2 m) * (radical F)^2 ≤ F^2

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R1.H2 := by
  intro hr hb k hk
  obtain ⟨e, he, hbound⟩ := hr k hk
  refine ⟨fun n => e n + e n, he.add he, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
  let F := ∏ m ∈ Finset.Ico n (n+k), m
  let P := ∏ m ∈ Finset.Ico n (n+k), B 2 m
  have hR : (0 : ℝ) < (radical F : ℕ) := by exact_mod_cast Nat.radical_pos F
  have hP : (P : ℝ) * ((radical F : ℕ) : ℝ)^2 ≤ (F : ℝ)^2 := by exact_mod_cast hb n k (by omega)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg F : (0 : ℝ) ≤ F) hn 2
  change (F : ℝ)^2 ≤ (((radical F : ℕ) : ℝ) * (n : ℝ) ^ (1 + e n))^2 at hs
  rw [mul_pow] at hs
  change (P : ℝ) ≤ (n : ℝ) ^ (2 + (e n + e n))
  rw [show (2 : ℝ) + (e n + e n) = (1 + e n) * (2 : ℕ) by push_cast; ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact le_of_mul_le_mul_left (by simpa only [mul_comm (P : ℝ)] using hP.trans hs) (sq_pos_of_pos hR)

end OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R2
