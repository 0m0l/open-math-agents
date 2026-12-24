import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1

/-!
Reduction `AgrawalConjecture.agrawal_conjecture.variants.popovych.R1.H2.R2` of Popovych's
variant of Agrawal's conjecture (`R1.H2`).

Unconditionally proves:
1. Complete elimination of all divisors `r ∣ 24` (`r ∈ {1, 2, 3, 4, 6, 8, 12, 24}`): whenever
   `n.gcd r = 1` and `r ∣ 24`, `(n^2 : ZMod r) = 1` holds unconditionally (since `(ZMod r)ˣ`
   has exponent dividing 2), forcing `5 ≤ r` and `¬ (r ∣ 24)`.
2. Elimination of prime `n`, forcing composite `4 ≤ n`.

Splits the remaining composite `n ≥ 4`, `¬ (r ∣ 24)` (`5 ≤ r`) frontier by squarefreeness of `n`:
- `H1`: Squarefree composite `n ≥ 6`.
- `H2`: Non-squarefree composite `n ≥ 4` (with an explicit prime `p ≠ 3`, `p^2 ∣ n`,
  `(3 : ZMod (p^2))^(p - 1) = 1`).
-/

-- Reduction AgrawalConjecture.agrawal_conjecture.variants.popovych.R1.H2.R2 of step AgrawalConjecture.agrawal_conjecture.variants.popovych.R1.H2
-- Credit: @danwahl

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R2

private lemma sq_eq_one_mod_of_dvd_24 {n r : ℕ} (hr : 0 < r) (hdvd : r ∣ 24)
    (hcop : n.gcd r = 1) : ((n ^ 2 : ℕ) : ZMod r) = 1 := by
  have h24 : r ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd
  have hmod : n ^ 2 % r = 1 % r := by
    have hcop_mod : (n % r).gcd r = 1 := by
      have hrec : r.gcd n = (n % r).gcd r := Nat.gcd_rec r n
      rw [Nat.gcd_comm] at hrec
      rw [← hrec, hcop]
    have hsq_mod : n ^ 2 % r = (n % r) ^ 2 % r := by
      simp [sq, Nat.mul_mod]
    rw [hsq_mod]
    have hm : n % r < r := Nat.mod_lt n hr
    generalize n % r = m at hcop_mod hm ⊢
    interval_cases r <;> (try norm_num at hdvd) <;>
      (try (interval_cases m <;> (first | exact absurd hcop_mod (by decide) | decide)))
  have h1 : ((n ^ 2 : ℕ) : ZMod r) = ((n ^ 2 % r : ℕ) : ZMod r) := by
    rw [ZMod.natCast_mod]
  rw [h1, hmod, ZMod.natCast_mod, Nat.cast_one]

/-- Squarefree composite `n ≥ 6` and `5 ≤ r` with `¬ (r ∣ 24)`. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 6 ≤ n → ¬ n.Prime → Squarefree n → 5 ≤ r → ¬ (r ∣ 24) → n.gcd r = 1 →
    let R := Polynomial (ZMod n)
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    (n ^ 2 : ZMod r) = 1

/-- Non-squarefree composite `n ≥ 4` and `5 ≤ r` with `¬ (r ∣ 24)` and the base-3 Wieferich
condition on prime-square divisors of `n`. -/
def H2 : Prop :=
  ∀ (n r : ℕ), 4 ≤ n → ¬ n.Prime → ¬ Squarefree n → 5 ≤ r → ¬ (r ∣ 24) → n.gcd r = 1 →
    let R := Polynomial (ZMod n)
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    (∀ p : ℕ, p.Prime → p ^ 2 ∣ n → p ≠ 3 ∧ (3 : ZMod (p ^ 2)) ^ (p - 1) = 1) →
    (n ^ 2 : ZMod r) = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1.H2 := by
  intro h1 h2 n r hn hr hcop R X I hcongr1 hcongr2 hwief
  by_cases hnp : n.Prime
  · exact Or.inl hnp
  · right
    by_cases hdvd24 : r ∣ 24
    · have h := sq_eq_one_mod_of_dvd_24 hr hdvd24 hcop
      simpa using h
    · have hr5 : 5 ≤ r := by
        by_contra hlt
        have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> exact hdvd24 (by norm_num)
      have hn4 : 4 ≤ n := by
        by_contra hlt
        have hcases : n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl <;> exact hnp (by norm_num)
      by_cases hsq : Squarefree n
      · have hn6 : 6 ≤ n := by
          by_contra hlt
          have hcases : n = 4 ∨ n = 5 := by omega
          rcases hcases with rfl | rfl
          · have h4 : ¬ Squarefree 4 := fun h => by
              have := h 2 ⟨1, by norm_num⟩
              exact absurd this (by decide)
            exact h4 hsq
          · exact hnp (by norm_num)
        exact h1 n r hn6 hnp hsq hr5 hdvd24 hcop hcongr1 hcongr2
      · exact h2 n r hn4 hnp hsq hr5 hdvd24 hcop hcongr1 hcongr2 hwief

end OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R2
