import OMAReductions.R_oeis_a332786_R1

-- Reduction oeis-a332786.R1.H2.R2 of step oeis-a332786.R1.H2
-- Credit: @Genovia35

/-!
A332786, mixed composites: a leading-digit sieve.

Write `S(n) = -1/n + ∑_{k=1}^{n} 2^(k-1)/k`, so that `a n` is its numerator.

`H1` (a finite ultrametric computation, valid for every odd prime `p`, no divisibility assumed):
if `p^J < n < 3 p^J`, `n ≠ 2 p^J` and `J ≥ 1`, the only terms of `S(n)` of `p`-adic valuation `-J`
are `k = p^J` and (when `n > 2 p^J`) `k = 2 p^J`; they add up to `2^(p^J-1) / p^J`, respectively
`2^(p^J-1) (1 + 2^(p^J-1)) / p^J`, and `1 + 2^(p^J-1) ≡ 2 (mod p)` by Fermat. Every other term,
and `-1/n`, has valuation at least `-(J-1)`. Hence `v_p(S(n)) = -J < 0` and `p ∤ a n`.

`H2` is the remaining tail: mixed composites `m` such that for every prime `p ∣ m` the leading
base-`p` digit of `m` is at least `3`. (For `m < 1500` this removes 163 of the 248 mixed
composites coprime to `6`.)
-/

namespace OMA.R_oeis_a332786_R1_H2_R2

open OMA.S_oeis_a332786

def H1 : Prop := ∀ p J n : ℕ, p.Prime → p ≠ 2 → 1 ≤ J → p^J < n → n < 3*p^J → n ≠ 2*p^J →
  ¬ ((p : ℤ) ∣ a n)

def H2 : Prop := ∀ m : ℕ, 1 < m → ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m →
  (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) →
  (∀ p J : ℕ, p.Prime → p ∣ m → p^J < m → 3*p^J < m) → ¬ ((m : ℤ)^2 ∣ a m)

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1.H2 := by
  intro h1 h2 m hm hc hm2 hm3 hmix hd
  refine h2 m hm hc hm2 hm3 hmix (fun p J hp hpm hlt => ?_) hd
  by_contra hn
  have hp2 : p ≠ 2 := fun h => hm2 (h ▸ hpm)
  have hJ : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · subst h
      exfalso
      simp at hlt hn
      omega
    · exact h
  have h3 : m < 3*p^J := by
    have : m ≠ 3*p^J := fun h => hm3 ⟨p^J, h⟩
    omega
  have h2p : m ≠ 2*p^J := fun h => hm2 ⟨p^J, h⟩
  apply h1 p J m hp hp2 hJ hlt h3 h2p
  have hpz : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
  exact (hpz.trans (dvd_pow_self _ (by norm_num))).trans hd

end OMA.R_oeis_a332786_R1_H2_R2
