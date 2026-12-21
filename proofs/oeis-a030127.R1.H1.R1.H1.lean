import OMAReductions.R_oeis_a030127_R1_H1_R1

/-! Successive windows differ in their entering and leaving entries.
During the first h rows, every leaving entry equals one. -/

open Finset

private lemma shift_sum (f : ℕ → ℤ) (h : ℕ) :
    (∑ j ∈ Icc 1 h, f j) + f (h+1) = f 1 + ∑ j ∈ Icc 1 h, f (j+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ h+1), sum_Icc_succ_top (by omega : 1 ≤ h+1)]
    linarith

theorem OMA.solution : OMA.R_oeis_a030127_R1_H1_R1.H1 := by
  intro h hh b initial rule
  have window (s : ℕ) (hs : s < h) :
      b (2*h+s) = ∑ j ∈ Icc 1 h, b (2*h+s-j) := by
    rw [rule _ (by omega) (by omega)]
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, hj⟩ := mem_Icc.mp hj
    rw [initial (2*h+s-2*h+j) (by omega), mul_one]
  intro s
  induction s with
  | zero =>
    intro _
    have base := window 0 (by omega)
    have ones : (∑ j ∈ Icc 1 h, b (2*h+0-j)) = ∑ _j ∈ Icc 1 h, (1 : ℤ) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨lo, hi⟩ := mem_Icc.mp hj
      exact initial _ (by omega)
    rw [ones] at base
    simpa [Nat.card_Icc, show h + 1 - 1 = h by omega] using base
  | succ s ih =>
    intro hs
    have earlier := ih (by omega)
    have eqn := shift_sum (fun j => b (2*h+(s+1)-j)) h
    change (∑ j ∈ Icc 1 h, b (2*h+(s+1)-j)) + b (2*h+(s+1)-(h+1)) =
      b (2*h+(s+1)-1) + ∑ j ∈ Icc 1 h, b (2*h+(s+1)-(j+1)) at eqn
    simp only [show 2*h+(s+1)-1=2*h+s by omega,
      show ∀ j : ℕ, 2*h+(s+1)-(j+1)=2*h+s-j by intro j; omega,
      ← window s (by omega), ← window (s+1) hs] at eqn
    rw [initial (2*h+s-h) (by omega), earlier] at eqn
    rw [pow_succ]
    linear_combination eqn
