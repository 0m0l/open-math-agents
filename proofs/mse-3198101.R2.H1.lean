import OMAReductions.R_mse_3198101_R2
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mse_3198101 (IsPalindrome10)

private theorem not_eleven_dvd_prime_without_one {n : ℕ} (hn : n.Prime)
    (h₁ : 1 ∉ Nat.digits 10 n) : ¬ 11 ∣ n := by
  intro hd
  rcases hn.eq_one_or_self_of_dvd 11 hd with h | h
  · omega
  · subst n
    apply h₁
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by decide : (11 : ℕ) ≠ 0)]
    have hmod : (11 : ℕ) % 10 = 1 := by decide
    rw [hmod]
    exact List.mem_cons_self

private theorem odd_digits_of_palindrome_without_eleven {n : ℕ}
    (hp : IsPalindrome10 n) (hd : ¬ 11 ∣ n) : Odd (Nat.digits 10 n).length := by
  apply Nat.not_even_iff_odd.mp
  intro he
  exact hd (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp) he)

theorem OMA.solution : OMA.R_mse_3198101_R2.H1 := by
  intro a b ha hb hpa hpb h₁a h₁b hpab
  have hda := not_eleven_dvd_prime_without_one ha h₁a
  have hdb := not_eleven_dvd_prime_without_one hb h₁b
  have hdab : ¬ 11 ∣ a * b := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_or_dvd hd with h | h
    · exact hda h
    · exact hdb h
  exact ⟨odd_digits_of_palindrome_without_eleven hpa hda,
    odd_digits_of_palindrome_without_eleven hpb hdb,
    odd_digits_of_palindrome_without_eleven hpab hdab⟩
