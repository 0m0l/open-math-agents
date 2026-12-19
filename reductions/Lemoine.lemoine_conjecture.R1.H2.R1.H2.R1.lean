import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1

-- Reduction Lemoine.lemoine_conjecture.R1.H2.R1.H2.R1 of step Lemoine.lemoine_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Extended Small-Prime Sieve (`p ≤ 37`, `q ≤ 29`) & Mod-30 Split for `Lemoine.lemoine_conjecture.R1.H2.R1.H2`

Reduces `OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1.H2` (the `n ≡ 5 (mod 6)`, `10001 < n` branch
of Lemoine's conjecture after discharging `p, q ≤ 7`) by exhausting all remaining primes below `41`
in the forced residue classes `p ≡ 1 (mod 6)` and `q ≡ 5 (mod 6)`, and splitting by divisibility
by `5`:

* `H1`: **Small-Prime Witness Discharge (`q ∈ {11, 17, 23, 29}`, `p ∈ {13, 19, 31, 37}`) & Mod-30
  Structure** —
  1. For every `n > 10001` with `n % 6 = 5`, if any of `n - 22, n - 34, n - 46, n - 58` or
     `(n - 13) / 2, (n - 19) / 2, (n - 31) / 2, (n - 37) / 2` is prime, then `n = p + 2 * q`
     with primes `13 ≤ p`, `11 ≤ q`, `p % 6 = 1`, `q % 6 = 5`.
  2. Every prime pair `p ≥ 43`, `q ≥ 41` with `p % 6 = 1`, `q % 6 = 5`, and `p + 2 * q = n`
     satisfies `p % 30 ∈ {1, 7, 13, 19}`, `q % 30 ∈ {11, 17, 23, 29}`, and when `n % 30 = 5`,
     `p % 5 = (3 * q) % 5`.
* `H2`: **5-Divisible Core (`n % 30 = 5`)** — all witnesses `p ≤ 37`, `q ≤ 29` excluded, asking
  for `43 ≤ p`, `41 ≤ q`, `p % 6 = 1`, `q % 6 = 5`, `p % 5 = (3 * q) % 5`, `p + 2 * q = n`.
* `H3`: **5-Coprime Core (`n % 6 = 5`, `n % 5 ≠ 0`)** — all witnesses `p ≤ 37`, `q ≤ 29` excluded,
  asking for `43 ≤ p`, `41 ≤ q`, `p % 6 = 1`, `q % 6 = 5`, `p + 2 * q = n`.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1

/-- Discharge of small prime witnesses `q ∈ {11, 17, 23, 29}` and `p ∈ {13, 19, 31, 37}` for
`n > 10001`, `n % 6 = 5`, together with mod-30 / mod-5 residue structure for `p ≥ 43, q ≥ 41`. -/
def H1 : Prop :=
  (∀ n : ℕ, 10001 < n → n % 6 = 5 →
    ((n - 22).Prime ∨ (n - 34).Prime ∨ (n - 46).Prime ∨ (n - 58).Prime ∨
      ((n - 13) / 2).Prime ∨ ((n - 19) / 2).Prime ∨ ((n - 31) / 2).Prime ∨ ((n - 37) / 2).Prime) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ 11 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n) ∧
  (∀ p q n : ℕ, p.Prime → q.Prime → 43 ≤ p → 41 ≤ q →
    p % 6 = 1 → q % 6 = 5 → p + 2 * q = n →
    (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧
    (q % 30 = 11 ∨ q % 30 = 17 ∨ q % 30 = 23 ∨ q % 30 = 29) ∧
    (n % 30 = 5 → p % 5 = (3 * q) % 5))

/-- 5-divisible surviving class (`n % 30 = 5`, `10001 < n`) after discharging all small prime
witnesses `q ∈ {2, 3, 5, 7, 11, 17, 23, 29}` and `p ∈ {3, 5, 7, 13, 19, 31, 37}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 30 = 5 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧
      p % 5 = (3 * q) % 5 ∧ p + 2 * q = n

/-- 5-coprime surviving class (`n % 6 = 5`, `n % 5 ≠ 0`, `10001 < n`) after discharging all small
prime witnesses `q ∈ {2, 3, 5, 7, 11, 17, 23, 29}` and `p ∈ {3, 5, 7, 13, 19, 31, 37}`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 6 = 5 → n % 5 ≠ 0 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n

theorem main : H1 → H2 → H3 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn h6 hq2 hq3 hq5 hq7 hp3 hp5 hp7
  obtain ⟨hsmall, _⟩ := h1
  by_cases hq11 : (n - 22).Prime
  · exact hsmall n hn h6 (Or.inl hq11)
  by_cases hq17 : (n - 34).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inl hq17))
  by_cases hq23 : (n - 46).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inr (Or.inl hq23)))
  by_cases hq29 : (n - 58).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inr (Or.inr (Or.inl hq29))))
  by_cases hp13 : ((n - 13) / 2).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp13)))))
  by_cases hp19 : ((n - 19) / 2).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp19))))))
  by_cases hp31 : ((n - 31) / 2).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp31)))))))
  by_cases hp37 : ((n - 37) / 2).Prime
  · exact hsmall n hn h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp37)))))))
  by_cases h5 : n % 5 = 0
  · have h30 : n % 30 = 5 := by omega
    obtain ⟨p, q, hp, hq, hp43, hq41, hp6, hq6, _, heq⟩ :=
      h2 n hn h30 hq2 hq3 hq5 hq7 hq11 hq17 hq23 hq29 hp3 hp5 hp7 hp13 hp19 hp31 hp37
    exact ⟨p, q, hp, hq, by omega, by omega, hp6, hq6, heq⟩
  · obtain ⟨p, q, hp, hq, hp43, hq41, hp6, hq6, heq⟩ :=
      h3 n hn h6 h5 hq2 hq3 hq5 hq7 hq11 hq17 hq23 hq29 hp3 hp5 hp7 hp13 hp19 hp31 hp37
    exact ⟨p, q, hp, hq, by omega, by omega, hp6, hq6, heq⟩

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1
