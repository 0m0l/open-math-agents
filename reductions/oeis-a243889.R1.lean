import OMAStatements.S_oeis_a243889
import Mathlib

-- Reduction oeis-a243889.R1 of A243889: Primes of the form 2*n^2+30*n+13.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a243889_R1

open OMA.S_oeis_a243889

/-- The conjecture for the tail with even index. -/
def H1 : Prop := ∀ n : ℕ, 30 ≤ n → Even n → (f n).Prime → f n ≠ 2281 →
  ¬ (2 ^ f n - 1).Prime

/-- The conjecture for the tail with odd index. -/
def H2 : Prop := ∀ n : ℕ, 30 ≤ n → ¬ Even n → (f n).Prime → f n ≠ 2281 →
  ¬ (2 ^ f n - 1).Prime

/-- A proper divisor `q < 2^31` of `2^p - 1` (with `32 ≤ p`) makes `2^p - 1` composite. -/
lemma composite_of_dvd (p q : ℕ) (hp : 32 ≤ p) (hq1 : 1 < q) (hq : q < 2 ^ 31)
    (hmod : 2 ^ p % q = 1) : ¬ (2 ^ p - 1).Prime := by
  intro hpr
  have hdvd : q ∣ 2 ^ p - 1 := by
    have := Nat.dvd_sub_mod (2 ^ p) (n := q)
    simpa [hmod] using this
  rcases hpr.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · have h2 : 2 ^ 32 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega

/-- 661 = f 12; the kernel verifies 1330270433 = 2*1006256*661 + 1 divides 2^661 - 1. -/
lemma cert_661 : ¬ (2 ^ 661 - 1).Prime :=
  composite_of_dvd 661 1330270433 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- 1201 = f 18; the kernel verifies 57649 = 2*24*1201 + 1 divides 2^1201 - 1. -/
lemma cert_1201 : ¬ (2 ^ 1201 - 1).Prime :=
  composite_of_dvd 1201 57649 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- Every value below 2281 except 661 and 1201 is composite (kernel trial division). -/
lemma composite_below :
    ∀ i : Fin 29, i.val + 1 ≠ 12 → i.val + 1 ≠ 18 → i.val + 1 ≠ 27 →
      ¬ (f (i.val + 1)).Prime := by
  decide +kernel

/-- The finite part: the conjecture for `1 ≤ n ≤ 29`, proved here by computation. -/
lemma small (n : ℕ) (hn1 : 1 ≤ n) (hn29 : n ≤ 29) (hp : (f n).Prime)
    (hne : f n ≠ 2281) : ¬ (2 ^ f n - 1).Prime := by
  have hlt : n - 1 < 29 := by omega
  let i : Fin 29 := ⟨n - 1, hlt⟩
  have hval : i.val + 1 = n := by dsimp [i]; omega
  have h := composite_below i
  simp only [hval] at h
  by_cases h12 : n = 12
  · subst h12
    have hv : f 12 = 661 := by norm_num [f]
    rw [hv]
    exact cert_661
  by_cases h18 : n = 18
  · subst h18
    have hv : f 18 = 1201 := by norm_num [f]
    rw [hv]
    exact cert_1201
  by_cases h27 : n = 27
  · subst h27
    have hv : f 27 = 2281 := by norm_num [f]
    exact absurd hv hne
  · exact absurd hp (h h12 h18 h27)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243889.main := by
  intro h1 h2 n hn1 hp hne
  by_cases hle : n ≤ 29
  · exact small n hn1 hle hp hne
  · have hn30 : 30 ≤ n := by omega
    by_cases he : Even n
    · exact h1 n hn30 he hp hne
    · exact h2 n hn30 he hp hne

end OMA.R_oeis_a243889_R1
