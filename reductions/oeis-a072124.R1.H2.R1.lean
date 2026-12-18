import OMAReductions.R_oeis_a072124_R1
import Mathlib.Data.Nat.Digits.Lemmas

/-! Remove one proved trailing zero for every multiple of ten in
the factorial. Counting ones is invariant under this shortening,
so the even and odd indices can be treated with normalized factorials. -/
namespace OMA.R_oeis_a072124_R1_H2_R1

private theorem trailingFactor (n : ℕ) : 10^(n/10)∣n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ]
    by_cases h : 10∣n+1
    · have e : (n+1)/10=n/10+1 := by omega
      rw [e,pow_succ']
      exact Nat.mul_dvd_mul h ih
    · have e : (n+1)/10=n/10 := by omega
      rw [e]
      exact ih.trans (Nat.dvd_mul_left _ _)

private def countShort (n : ℕ) : ℕ :=
  (Nat.digits 10 (n.factorial/(10^(n/10)))).count 1

private theorem count_eq (n : ℕ) :
    (Nat.digits 10 n.factorial).count 1 = countShort n := by
  have eq := Nat.mul_div_cancel' (trailingFactor n)
  have pos : 0<n.factorial/(10^(n/10)) := Nat.pos_of_mul_pos_left
    (eq.symm ▸ Nat.factorial_pos n)
  unfold countShort
  conv_lhs => rw [← eq,Nat.digits_base_pow_mul (by decide : 1<10) pos]
  simp [List.count_replicate]

def H1 : Prop := ∀ k : ℕ, 27336<k → Even k → countShort k≤10000 →
  ∃ j : ℕ, j≤27336 ∧ countShort j=countShort k

def H2 : Prop := ∀ k : ℕ, 27336<k → Odd k → countShort k≤10000 →
  ∃ j : ℕ, j≤27336 ∧ countShort j=countShort k

theorem main : H1 → H2 → OMA.R_oeis_a072124_R1.H2 := by
  intro even odd k hk small
  rw [count_eq] at small
  have witness : ∃ j : ℕ, j≤27336 ∧ countShort j=countShort k := by
    rcases Nat.even_or_odd k with h|h
    · exact even k hk h small
    · exact odd k hk h small
  obtain ⟨j,hj,he⟩ := witness
  exact ⟨j,hj,by simpa only [count_eq] using he⟩

end OMA.R_oeis_a072124_R1_H2_R1
