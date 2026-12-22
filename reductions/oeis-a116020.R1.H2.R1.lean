import OMAReductions.R_oeis_a116020_R1

/-!
Additional proper divisors for the odd exponent branch of OEIS A116020.
The parent provides the power periodicity and proper-divisor criterion.
Credit: @kimihiro64; builds on the merged reduction by @Value-DD.
-/

namespace OMA.R_oeis_a116020_R1_H2_R1

open OMA.R_oeis_a116020_R1

private theorem large (n : ℕ) (hn : 4 ≤ n) : 10000 ≤ 10 ^ n := by
  change 10 ^ 4 ≤ 10 ^ n
  exact Nat.pow_le_pow_right (by norm_num) hn

private theorem cut0 (n : ℕ) (hn : 4 ≤ n) (hr : n % 42 = 9) :
    ¬ (4 * 10 ^ n + 1).Prime := by
  intro hp
  have hm := pmod n 42 127 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 127) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut1 (n : ℕ) (hn : 4 ≤ n) (hr : n % 50 = 47) :
    ¬ (4 * 10 ^ n + 1).Prime := by
  intro hp
  have hm := pmod n 50 251 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 251) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut2 (n : ℕ) (hn : 4 ≤ n) (hr : n % 46 = 9) :
    ¬ (4 * 10 ^ n + 1).Prime := by
  intro hp
  have hm := pmod n 46 47 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 47) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut3 (n : ℕ) (hn : 4 ≤ n) (hr : n % 46 = 35) :
    ¬ ((4 * 10 ^ n - 13) / 9).Prime := by
  intro hp
  have hm := pmod n 46 423 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 47) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut4 (n : ℕ) (hn : 4 ≤ n) (hr : n % 69 = 48) :
    ¬ ((4 * 10 ^ n - 13) / 9).Prime := by
  intro hp
  have hm := pmod n 69 2493 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 277) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut5 (n : ℕ) (hn : 4 ≤ n) (hr : n % 58 = 37) :
    ¬ (4 * 10 ^ n + 1).Prime := by
  intro hp
  have hm := pmod n 58 59 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 59) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut6 (n : ℕ) (hn : 4 ≤ n) (hr : n % 58 = 31) :
    ¬ ((4 * 10 ^ n - 13) / 9).Prime := by
  intro hp
  have hm := pmod n 58 531 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 59) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private theorem cut7 (n : ℕ) (hn : 4 ≤ n) (hr : n % 43 = 15) :
    ¬ (4 * 10 ^ n + 1).Prime := by
  intro hp
  have hm := pmod n 43 173 (by norm_num)
  rw [hr] at hm
  norm_num at hm
  have hb := large n hn
  generalize 10 ^ n = t at hp hm hb
  exact np hp (r := 173) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by norm_num) (by omega)

private def Residual (n : ℕ) : Prop :=
  n % 5 ≠ 1 ∧ n % 13 ≠ 7 ∧ n % 18 ≠ 15 ∧ n % 21 ≠ 2 ∧ n % 22 ≠ 17 ∧
  n % 42 ≠ 9 ∧
  n % 50 ≠ 47 ∧
  n % 46 ≠ 9 ∧
  n % 46 ≠ 35 ∧
  n % 69 ≠ 48 ∧
  n % 58 ≠ 37 ∧
  n % 58 ≠ 31 ∧
  n % 43 ≠ 15

/-- Surviving odd exponents that are 3 modulo 12. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 12 = 3 → Residual n →
    ¬ ((4 * 10 ^ n + 1).Prime ∧ ((4 * 10 ^ n - 13) / 9).Prime)

/-- Surviving odd exponents that are 9 modulo 12. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 12 = 9 → Residual n →
    ¬ ((4 * 10 ^ n + 1).Prime ∧ ((4 * 10 ^ n - 13) / 9).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a116020_R1.H2 := by
  intro h1 h2 n hn h6 m5 m13 m18 m21 m22 both
  have good : Residual n := by
    refine ⟨m5, m13, m18, m21, m22, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => cut0 n hn h both.1
    · exact fun h => cut1 n hn h both.1
    · exact fun h => cut2 n hn h both.1
    · exact fun h => cut3 n hn h both.2
    · exact fun h => cut4 n hn h both.2
    · exact fun h => cut5 n hn h both.1
    · exact fun h => cut6 n hn h both.2
    · exact fun h => cut7 n hn h both.1
  have split : n % 12 = 3 ∨ n % 12 = 9 := by omega
  rcases split with h | h
  · exact h1 n hn h good both
  · exact h2 n hn h good both

end OMA.R_oeis_a116020_R1_H2_R1

