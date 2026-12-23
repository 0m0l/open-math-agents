import OMAStatements.S_mo_510780

namespace OMA.R_mo_510780_R1

open scoped BigOperators
open OMA.S_mo_510780 (sumFour dyadicSum additiveCharacter)

-- Credit: @bigdegenenergy
-- The half-modulus shift eliminates the multiples of four for even n.
def H1 : Prop :=
  ∀ (n c : ℕ) [NeZero c], Even n → 4 ∣ c → sumFour n c = 0

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

def H4 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_510780.main := by
  intro h1 h2 h3 h4 n hn
  let f (c : ℕ) : ℂ := if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩
  let A (C : ℕ) := ∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => 4 ∣ c), f c
  let B (C : ℕ) := ∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c), f c
  have split (C : ℕ) : dyadicSum n C = A C + B C :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico C (2 * C)) (fun c => 4 ∣ c) f).symm
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨ε, K, hε, hK, hB⟩ := h2 n hn he
    refine ⟨ε, K, hε, hK, fun C hC => ?_⟩
    have hzero : A C = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hd := (Finset.mem_filter.mp hc).2
      dsimp [f]
      split_ifs with hz
      · rfl
      · exact @h1 n c ⟨hz⟩ he hd
    rw [split, hzero, zero_add]
    exact hB C hC
  · obtain ⟨εa, Ka, ha, hKa, hA⟩ := h3 n hn ho
    obtain ⟨εb, Kb, hb, hKb, hB⟩ := h4 n hn ho
    refine ⟨min εa εb, Ka + Kb, lt_min ha hb, add_pos hKa hKb, fun C hC => ?_⟩
    have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have ma : (C : ℝ) ^ (2 - εa) ≤ (C : ℝ) ^ (2 - min εa εb) :=
      Real.rpow_le_rpow_of_exponent_le hCr (sub_le_sub_left (min_le_left _ _) _)
    have mb : (C : ℝ) ^ (2 - εb) ≤ (C : ℝ) ^ (2 - min εa εb) :=
      Real.rpow_le_rpow_of_exponent_le hCr (sub_le_sub_left (min_le_right _ _) _)
    rw [split]
    calc
      ‖A C + B C‖ ≤ ‖A C‖ + ‖B C‖ := norm_add_le _ _
      _ ≤ Ka * (C : ℝ) ^ (2 - εa) + Kb * (C : ℝ) ^ (2 - εb) :=
        add_le_add (hA C hC) (hB C hC)
      _ ≤ (Ka + Kb) * (C : ℝ) ^ (2 - min εa εb) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ma hKa.le)
          (mul_le_mul_of_nonneg_left mb hKb.le)

end OMA.R_mo_510780_R1
