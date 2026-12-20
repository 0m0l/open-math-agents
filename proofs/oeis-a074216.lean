import OMAStatements.S_oeis_a074216
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring

open Finset OMA.S_oeis_a074216 ArithmeticFunction

private lemma gm (p n : ℕ) (hp : 2 ≤ p) : (∑ k ∈ range (n + 1), p ^ k) % p = 1 := by
  rw [sum_range_succ', pow_zero]
  obtain ⟨c, hc⟩ : p ∣ ∑ k ∈ range n, p ^ (k + 1) := dvd_sum fun k _ => dvd_pow_self p (Nat.succ_ne_zero k)
  rw [hc, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma tso (r : ℕ) (hr : 1 ≤ r) : sigma 1 (2 * r ^ 2) % 2 = 1 := by
  have og (p n : ℕ) (hp : p % 2 = 1) : (∑ k ∈ range n, p ^ k) % 2 = n % 2 := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]; omega
  have sqo : ∀ s : ℕ, s % 2 = 1 → sigma 1 (s ^ 2) % 2 = 1 := fun s => by
    induction s using Nat.recOnPosPrimePosCoprime with
    | prime_pow p n hp hn =>
      intro hs; have hp2 : p % 2 = 1 := by
        rcases Nat.even_or_odd p with ⟨c, _⟩ | hpo
        · exfalso; have : 2 ∣ p ^ n := (show 2 ∣ p from ⟨c, by omega⟩).trans (dvd_pow_self p (by omega)); omega
        · exact Nat.odd_iff.1 hpo
      rw [← pow_mul, sigma_one_apply_prime_pow hp, og p _ hp2]; omega
    | zero => intro h; simp at h
    | one => intro _; simp
    | coprime a b _ _ hab iha ihb =>
      intro hs; have hodd := Nat.odd_mul.1 (Nat.odd_iff.2 hs)
      have h := Nat.mul_mod (sigma 1 (a ^ 2)) (sigma 1 (b ^ 2)) 2
      rw [iha (Nat.odd_iff.1 hodd.1), ihb (Nat.odd_iff.1 hodd.2)] at h
      rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow 2 2 hab)]; omega
  obtain ⟨a, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show r ≠ 0 by omega) 2 (by norm_num)
  have h1 : sigma 1 (2 ^ (2 * a + 1)) % 2 = 1 := by rw [sigma_one_apply_prime_pow Nat.prime_two]; exact gm 2 _ le_rfl
  have h := Nat.mul_mod (sigma 1 (2 ^ (2 * a + 1))) (sigma 1 (s ^ 2)) 2
  rw [h1, sqo s (by omega)] at h
  rw [show 2 * (2 ^ a * s) ^ 2 = 2 ^ (2 * a + 1) * s ^ 2 by ring,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow _ _ (Nat.prime_two.coprime_iff_not_dvd.2 hs))]; omega

private lemma ky (r : ℕ) (hr : 1 ≤ r) : IsInA074216 (r ^ 2) ↔ IsInA072864 r := by
  have ti : 3 ∣ sigma 1 (3 * r ^ 2) ↔ 3 ∣ sigma 1 (r ^ 2) := by
    obtain ⟨b, t, ht, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show r ≠ 0 by omega) 3 (by norm_num)
    have hc (e) : Nat.Coprime (3 ^ e) (t ^ 2) := Nat.Coprime.pow _ _ (Nat.prime_three.coprime_iff_not_dvd.2 ht)
    have hs (e) : Nat.Coprime 3 (sigma 1 (3 ^ e)) := by
      rw [Nat.prime_three.coprime_iff_not_dvd, sigma_one_apply_prime_pow Nat.prime_three]; have := gm 3 e (by norm_num); omega
    rw [show 3 * (3 ^ b * t) ^ 2 = 3 ^ (2 * b + 1) * t ^ 2 by ring, show (3 ^ b * t) ^ 2 = 3 ^ (2 * b) * t ^ 2 by ring,
      isMultiplicative_sigma.map_mul_of_coprime (hc _), isMultiplicative_sigma.map_mul_of_coprime (hc _),
      (hs _).dvd_mul_left, (hs _).dvd_mul_left]
  have se (m) : OMA.S_oeis_a074216.sigma m = sigma 1 m := (sigma_one_apply m).symm
  unfold IsInA074216 IsInA072864; rw [se, se, ← ti]; constructor
  · rintro ⟨-, -, h3⟩; refine ⟨hr, fun k hk hd => ?_, h3⟩
    by_contra hk3; obtain rfl : k = 2 := by omega
    rw [se] at hd; have := tso r hr; omega
  · rintro ⟨-, -, h3⟩; exact ⟨Nat.one_le_pow _ _ (by omega), ⟨r, rfl⟩, h3⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a074216.main := ⟨fun m => ⟨by
  rintro ⟨hm, ⟨r, rfl⟩, h3⟩
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hm
    · exact h
  exact ⟨r, (ky r hr).1 ⟨hm, ⟨r, rfl⟩, h3⟩, rfl⟩, fun ⟨r, hr, e⟩ => e ▸ (ky r hr.1).2 hr⟩, ky⟩
