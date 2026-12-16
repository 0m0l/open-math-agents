import OMAStatements.S_mse_3198101
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3198101_R2

open OMA.S_mse_3198101 (IsPalindrome10)

private theorem eleven_not_dvd {n : ℕ} (hp : n.Prime)
    (h₁ : 1 ∉ Nat.digits 10 n) : ¬ 11 ∣ n := by
  intro hd
  rcases hp.eq_one_or_self_of_dvd 11 hd with he | he
  · exact (by decide : (11 : ℕ) ≠ 1) he
  · apply h₁
    rw [← he, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ))
      (by decide : (11 : ℕ) ≠ 0)]
    exact List.mem_cons_self

private theorem odd_length_of_eleven_not_dvd {n : ℕ} (hp : IsPalindrome10 n)
    (hd : ¬ 11 ∣ n) : Odd (Nat.digits 10 n).length := by
  by_contra h
  exact hd (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp)
    (Nat.not_odd_iff_even.mp h))

/-- The even-length case is empty: both factors and their product have odd digit counts. -/
def H1 : Prop :=
  ∀ a b : ℕ, a.Prime → b.Prime → IsPalindrome10 a → IsPalindrome10 b →
    1 ∉ Nat.digits 10 a → 1 ∉ Nat.digits 10 b → IsPalindrome10 (a * b) →
    Odd (Nat.digits 10 a).length ∧ Odd (Nat.digits 10 b).length ∧
      Odd (Nat.digits 10 (a * b)).length

/-- The remaining finiteness question concerns only odd digit counts. -/
def H2 : Prop :=
  {p : ℕ × ℕ |
    p.1.Prime ∧ p.2.Prime ∧ IsPalindrome10 p.1 ∧ IsPalindrome10 p.2 ∧
    1 ∉ Nat.digits 10 p.1 ∧ 1 ∉ Nat.digits 10 p.2 ∧ IsPalindrome10 (p.1 * p.2) ∧
    Odd (Nat.digits 10 p.1).length ∧ Odd (Nat.digits 10 p.2).length ∧
    Odd (Nat.digits 10 (p.1 * p.2)).length}.Finite

theorem odd_digit_counts : H1 := by
  intro a b ha hb hpa hpb hna hnb hpab
  have hda := eleven_not_dvd ha hna
  have hdb := eleven_not_dvd hb hnb
  have hdab : ¬ 11 ∣ a * b := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_or_dvd hd with hd | hd
    · exact hda hd
    · exact hdb hd
  exact ⟨odd_length_of_eleven_not_dvd hpa hda, odd_length_of_eleven_not_dvd hpb hdb,
    odd_length_of_eleven_not_dvd hpab hdab⟩

theorem main : H1 → H2 → type_of% @OMA.S_mse_3198101.main := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  apply h₂.subset
  intro p hp
  obtain ⟨ha, hb, hpa, hpb, hna, hnb, hpab⟩ := hp
  exact ⟨ha, hb, hpa, hpb, hna, hnb, hpab, h₁ p.1 p.2 ha hb hpa hpb hna hnb hpab⟩

end OMA.R_mse_3198101_R2
