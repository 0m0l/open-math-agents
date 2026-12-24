import OMAStatements.S_oeis_a124247

namespace OMA.R_oeis_a124247_R1

def H1 : Prop :=
  ∀ n : ℕ, 345 ≤ n → n % 4 = 1 → ¬ OMA.S_oeis_a124247.InSeq n

def H2 : Prop :=
  ∀ n : ℕ, 343 ≤ n → n % 4 = 3 → ¬ OMA.S_oeis_a124247.InSeq n

section Helpers

private theorem doubleFactorial_pos (n : ℕ) : 0 < Nat.doubleFactorial n := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [Nat.doubleFactorial]
    | succ k =>
      cases k with
      | zero => simp [Nat.doubleFactorial]
      | succ r =>
        have hrec : Nat.doubleFactorial (r + 2) = (r + 2) * Nat.doubleFactorial r := rfl
        rw [hrec]
        exact Nat.mul_pos (by omega) (ih r (by omega))

private theorem two_dvd_doubleFactorial_of_even_pos {k : ℕ} (hk : 1 ≤ k) :
    2 ∣ Nat.doubleFactorial (2 * k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [Nat.doubleFactorial]
    · have hrec : Nat.doubleFactorial (2 * (m + 1)) =
          (2 * m + 2) * Nat.doubleFactorial (2 * m) := by
        rw [show 2 * (m + 1) = (2 * m) + 2 by omega]
        rfl
      rw [hrec]
      exact dvd_mul_of_dvd_right (ih (by omega)) _

private theorem even_not_inSeq {n : ℕ} (he : Even n) : ¬ OMA.S_oeis_a124247.InSeq n := by
  rintro ⟨_, hprime, _⟩
  rcases he with ⟨k, rfl⟩
  rw [← two_mul] at hprime
  by_cases hk : k = 0
  · subst hk
    norm_num [Nat.doubleFactorial] at hprime
  · have hdvd : 2 ∣ Nat.doubleFactorial (2 * k) + 8 :=
      dvd_add (two_dvd_doubleFactorial_of_even_pos (by omega)) (by norm_num)
    have hpos : 0 < Nat.doubleFactorial (2 * k) := doubleFactorial_pos (2 * k)
    rcases hprime.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega

private theorem odd_of_inSeq {n : ℕ} (h : OMA.S_oeis_a124247.InSeq n) : Odd n := by
  rcases Nat.even_or_odd n with he | ho
  · exact absurd h (even_not_inSeq he)
  · exact ho

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124247.main := by
  intro h1 h2 n hn
  by_contra hgt
  have ho : Odd n := odd_of_inSeq hn
  rcases ho with ⟨k, rfl⟩
  by_cases hmod : (2 * k + 1) % 4 = 1
  · exact h1 (2 * k + 1) (by omega) hmod hn
  · exact h2 (2 * k + 1) (by omega) (by omega) hn

end OMA.R_oeis_a124247_R1
