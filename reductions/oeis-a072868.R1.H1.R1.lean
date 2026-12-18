import OMAReductions.R_oeis_a072868_R1

/-!
# Reduction oeis-a072868.R1.H1.R1: parity of the aliquot sum for odd `k`

Let `k` be odd and `m = σ(k) - k`, and suppose `σ(m) = k`, so `σ(m)` is odd.

* If `m` is odd, then pairing each divisor `d` of `m` with `m / d` shows that `σ(m)` is even
  unless `m` is a square. So `m = s^2` with `s` odd.
* If `m` is even, then `m ≠ 0` (since `σ(0) = 0 ≠ k`), so `m = 2^a t` with `a ≥ 1` and `t` odd.
  By multiplicativity `σ(m) = σ(2^a) σ(t)`, so `σ(t)` is odd and `t = s^2` with `s` odd.

So we only need to rule out an odd square aliquot sum (H1) and an aliquot sum of the form
`2^a s^2` with `a ≥ 1` and `s` odd (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a072868_R1_H1_R1

open ArithmeticFunction

/-- The aliquot sum of odd `k` is an odd square. -/
def H1 : Prop :=
  ∀ k s : ℕ, 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

/-- The aliquot sum of odd `k` is `2^a` times an odd square, `a ≥ 1`. -/
def H2 : Prop :=
  ∀ k a s : ℕ, 1 ≤ k → Odd k → 1 ≤ a → Odd s → sigma 1 k - k = 2 ^ a * s ^ 2 →
    sigma 1 (2 ^ a * s ^ 2) ≠ k

/-- For odd `m` with `σ(m)` odd, `m` is a perfect square. -/
theorem isSquare_of_odd_sigma (k : ℕ) (hk : Odd k) (hs : Odd (sigma 1 k)) : IsSquare k := by
  by_contra hns
  have hk0 : k ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hk)
  have hsum : ∑ d ∈ k.divisors, (d : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => k / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hdk := Nat.dvd_of_mem_divisors hd
      have h1 : Odd d := hk.of_dvd_nat hdk
      have h2 : Odd (k / d) := hk.of_dvd_nat (Nat.div_dvd_of_dvd hdk)
      rw [(ZMod.natCast_eq_one_iff_odd).2 h1, (ZMod.natCast_eq_one_iff_odd).2 h2]
      decide
    · intro d hd _ heq
      apply hns
      refine ⟨d, ?_⟩
      have hdk := Nat.dvd_of_mem_divisors hd
      have := Nat.div_mul_cancel hdk
      rw [heq] at this
      exact this.symm
    · intro d hd
      have hdk := Nat.dvd_of_mem_divisors hd
      exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdk, hk0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk0
  have hcast : ((sigma 1 k : ℕ) : ZMod 2) = 0 := by
    rw [sigma_one_apply, Nat.cast_sum]
    exact hsum
  rw [ZMod.natCast_eq_zero_iff_even] at hcast
  exact (Nat.not_even_iff_odd.2 hs) hcast

/-- An odd square has an odd root. -/
theorem odd_root {t s : ℕ} (ht : Odd t) (h : t = s * s) : Odd s := by
  rw [h] at ht
  exact (Nat.odd_mul.mp ht).1

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1.H1 := by
  intro h1 h2 k hk hko heq
  set m := sigma 1 k - k with hm
  have hσm : Odd (sigma 1 m) := by rw [heq]; exact hko
  rcases Nat.even_or_odd m with hme | hmo
  · -- even aliquot sum
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at heq
      simp at heq
      omega
    obtain ⟨a, t, ht, hmt⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, pow_zero, one_mul] at hmt
        rw [hmt] at hme
        exact absurd hme (Nat.not_even_iff_odd.2 ht)
      · exact h
    have hcop : Nat.Coprime (2 ^ a) t :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ht)
    have hmul : sigma 1 m = sigma 1 (2 ^ a) * sigma 1 t := by
      rw [hmt]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
    have hσt : Odd (sigma 1 t) := by
      rw [hmul] at hσm; exact (Nat.odd_mul.mp hσm).2
    obtain ⟨s, hs⟩ := isSquare_of_odd_sigma t ht hσt
    have hso := odd_root ht hs
    apply h2 k a s hk hko ha hso
    · rw [← hm, hmt, hs, sq]
    · rw [sq, ← hs, ← hmt]; exact heq
  · -- odd aliquot sum
    obtain ⟨s, hs⟩ := isSquare_of_odd_sigma m hmo hσm
    have hso := odd_root hmo hs
    apply h1 k s hk hko hso
    · rw [← hm, hs, sq]
    · rw [sq, ← hs]; exact heq

end OMA.R_oeis_a072868_R1_H1_R1
