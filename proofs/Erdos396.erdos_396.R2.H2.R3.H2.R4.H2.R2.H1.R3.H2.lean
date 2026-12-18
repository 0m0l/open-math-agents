import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H1.R3.H2
-- Credit: @LK46DPA

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3.H2 := by
  classical
  intro k K B M T hK hM hU
  by_cases hT0 : T = 0
  · subst hT0; exact Nat.zero_le _
  set U := (range T).filter fun t =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T
  set V := (range T).filter fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
      p ^ 2 ≤ 2 * (M * (t + 1) - 1)
  set U₁ := U.filter fun t => 2 * K * (t + 1) < T
  set U₂ := U.filter fun t => ¬ 2 * K * (t + 1) < T
  have hpart : U₁.card + U₂.card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun t => 2 * K * (t + 1) < T)
  have hU1_sub : U₁ ⊆ range ((T - 1) / (2 * K)) := by
    intro t ht
    rw [mem_filter] at ht
    rw [mem_range]
    have hlt : t + 1 ≤ (T - 1) / (2 * K) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]; omega)
    omega
  have hU1_card : 2 * K * U₁.card ≤ T := by
    calc
      2 * K * U₁.card ≤ 2 * K * ((T - 1) / (2 * K)) :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hU1_sub).trans_eq (card_range _))
      _ ≤ T - 1 := Nat.mul_div_le (T - 1) (2 * K)
      _ ≤ T := Nat.sub_le T 1
  have hU2_sub : U₂ ⊆ V := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htU, htge⟩ := ht
    rw [mem_filter] at htU ⊢
    refine ⟨htU.1, fun p hp _ i hi hdvd => ?_⟩
    have hp2 : 2 * K * p ^ 2 ≤ M * T := htU.2 i hi p hp hdvd
    have hMT : M * T ≤ 2 * K * (M * (t + 1)) := by
      have : T ≤ 2 * K * (t + 1) := by omega
      calc
        M * T ≤ M * (2 * K * (t + 1)) := Nat.mul_le_mul_left M this
        _ = 2 * K * (M * (t + 1)) := by ring
    have hle1 : p ^ 2 ≤ M * (t + 1) :=
      Nat.le_of_mul_le_mul_left (hp2.trans hMT) (by omega : 0 < 2 * K)
    have hM2 : 2 ≤ M * (t + 1) := by
      have : 2 ≤ M := by omega
      exact this.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
    omega
  have h2T : 2 * T ≤ 2 * K * U.card := by nlinarith
  have hsum : 2 * K * U₁.card + 2 * K * U₂.card = 2 * K * U.card := by
    rw [← Nat.mul_add, hpart]
  have h2V : 2 * K * U₂.card ≤ 2 * K * V.card :=
    Nat.mul_le_mul_left _ (Finset.card_le_card hU2_sub)
  omega
