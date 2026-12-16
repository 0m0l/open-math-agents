import OMAReductions.R_oeis_a064807_R1_H1_R1

/-!
# Reduction oeis-a064807.R1.H1.R1.H3.R1: `m = n / 3` is an odd multiperfect number with index `3j`

The step `H3` says that no odd `n ≡ 6 (mod 9)` satisfies `n ∣ σ(n)`.

Write `n = 3m`. Since `n ≡ 6 (mod 9)`, we get `m ≡ 2 (mod 3)`, so `gcd(3, m) = 1` and `m` is odd.
By multiplicativity `σ(n) = σ(3) σ(m) = 4 σ(m)`. From `σ(n) = c n` we get `4 σ(m) = 3 c m`. Since
`3m` is odd, `4 ∣ c`. Writing `c = 4j` gives `σ(m) = 3 j m` with `j ≥ 1`.

So `m` is an odd multiperfect number coprime to `3`, with index divisible by `3`. We split it
into index exactly `3` (H1) and index `3j` with `j ≥ 2` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a064807_R1_H1_R1_H3_R1

open ArithmeticFunction

/-- No odd `m ≡ 2 (mod 3)` with `σ(m) = 3m`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Odd m → m % 3 = 2 → sigma 1 m ≠ 3 * m

/-- No odd `m ≡ 2 (mod 3)` with `σ(m) = 3jm`, `j ≥ 2`. -/
def H2 : Prop := ∀ m j : ℕ, 0 < m → Odd m → m % 3 = 2 → 2 ≤ j → sigma 1 m ≠ 3 * j * m

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H1_R1.H3 := by
  intro h1 h2 n hn hdvd hodd h9
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
  have hm3 : m % 3 = 2 := by omega
  have hm0 : 0 < m := by omega
  have hmodd : Odd m := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨(m - 1) / 2, by omega⟩
  have hcop3 : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  have h3 : sigma 1 3 = 4 := by
    rw [sigma_one_apply]
    decide
  obtain ⟨c, hc⟩ := hdvd
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop3, h3] at hc
  have hcop4 : Nat.Coprime 4 (3 * m) := by
    have : Nat.Coprime 2 (3 * m) := Nat.coprime_two_left.mpr hodd
    exact Nat.Coprime.pow_left 2 this
  have h4 : 4 ∣ c := hcop4.dvd_of_dvd_mul_right ⟨sigma 1 m, by rw [hc]; ring⟩
  obtain ⟨j, rfl⟩ := h4
  have hs : sigma 1 m = 3 * j * m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num)
    rw [hc]
    ring
  have hpos := sigma_pos 1 m hm0.ne'
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with h | h | h
  · subst h
    simp at hs
    omega
  · subst h
    exact h1 m hm0 hmodd hm3 (by rw [hs])
  · exact h2 m j hm0 hmodd hm3 h hs

end OMA.R_oeis_a064807_R1_H1_R1_H3_R1
