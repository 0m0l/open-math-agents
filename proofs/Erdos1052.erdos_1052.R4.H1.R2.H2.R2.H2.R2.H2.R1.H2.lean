import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1

-- Credit: @JinhyeokYun
/-! Products strictly below two stay uniformly away from two at each
fixed length. Removing any one denominator from a solution then bounds it.
The gap formulation is inspired by Erdos1052.erdos_1052.R6.H3.R3.H1.R2.H2.R2.H2. -/

namespace UnitaryGap1052
open Finset

private theorem remove (N D y δ : ℕ) (hN : 0 < N)
    (h : (1 + y) * N + δ = 2 * (y * D)) :
    ∃ d : ℕ, 0 < d ∧ N + d = 2 * D ∧ N + δ = y * d := by
  have hlt : N < 2 * D := by
    by_contra! hge
    nlinarith only [h, hN, Nat.zero_le δ, Nat.mul_le_mul_left y hge]
  refine ⟨2 * D - N, by omega, by omega, ?_⟩
  have e : N + (2 * D - N) = 2 * D := by omega
  nlinarith only [h, congrArg (fun z : ℕ => y * z) e]

/-- For N/D < 2, the relative deficit (2D - N)/N has a positive
lower bound depending only on the number of factors. -/
theorem gap (K : ℕ) :
    ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ) (δ : ℕ), s.card ≤ K → 0 < δ →
      (∏ i ∈ s, (1 + x i)) + δ = 2 * (∏ i ∈ s, x i) →
      (∏ i ∈ s, (1 + x i)) ≤ B * δ := by
  induction K with
  | zero =>
    refine ⟨1, fun s x δ hk hd _ => ?_⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hk), prod_empty, one_mul]
    exact hd
  | succ K ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨2 * B + (1 + 2 * B) ^ (K + 1), ?_⟩
    intro s x δ hk hd he
    rcases em (∀ i ∈ s, x i ≤ 2 * B) with small | large
    · calc
        _ ≤ ∏ _i ∈ s, (1 + 2 * B) :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => Nat.add_le_add_left (small i hi) _)
        _ = (1 + 2 * B) ^ s.card := prod_const _
        _ ≤ (1 + 2 * B) ^ (K + 1) := Nat.pow_le_pow_right (by omega) hk
        _ ≤ _ := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hd)
    push Not at large
    obtain ⟨i, hi, hlarge⟩ := large
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ x hi] at he
    obtain ⟨d, hd', hrest, hsplit⟩ := remove _ _ _ _ (prod_pos fun _ _ => by omega) he
    have hbound := hB (s.erase i) x d (by rw [card_erase_of_mem hi]; omega) hd' hrest
    have hweight : (1 + x i) * d ≤ 2 * δ := by
      nlinarith only [hsplit, hbound, Nat.mul_le_mul_right d hlarge]
    rw [← mul_prod_erase _ _ hi]
    calc
      _ ≤ (1 + x i) * (B * d) := Nat.mul_le_mul_left _ hbound
      _ = B * ((1 + x i) * d) := by ring
      _ ≤ B * (2 * δ) := Nat.mul_le_mul_left B hweight
      _ = 2 * B * δ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem entry (s : Finset ℕ) (x : ℕ → ℕ) (i : ℕ) (hi : i ∈ s)
    (he : (∏ j ∈ s, (1 + x j)) = 2 * (∏ j ∈ s, x j)) :
    ∃ d : ℕ, 0 < d ∧ (∏ j ∈ s.erase i, (1 + x j)) + d = 2 * (∏ j ∈ s.erase i, x j) ∧
      (∏ j ∈ s.erase i, (1 + x j)) = x i * d := by
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ x hi] at he
  simpa only [add_zero] using remove _ _ _ 0 (prod_pos fun _ _ => by omega)
    ((Nat.add_zero _).trans he)

end UnitaryGap1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro K
  obtain ⟨B, hB⟩ := UnitaryGap1052.gap K
  refine ⟨B, ?_⟩
  intro s x hk _ he i hi
  obtain ⟨d, hd, hrest, hentry⟩ := UnitaryGap1052.entry s x i hi he
  have h := hB (s.erase i) x d ((Finset.card_erase_le ..).trans hk) hd hrest
  rw [hentry] at h
  exact Nat.le_of_mul_le_mul_right h hd
