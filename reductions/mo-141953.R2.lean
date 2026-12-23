import OMAStatements.S_mo_141953

/-!
Reduction for the prime-divisor-set question, credited to @bigdegenenergy.
When one prime power is 5, the other base must be 13. The prime 7 then
separates the two minus-one supports, independently of the other exponent.
-/

namespace OMA.R_mo_141953_R2

/-- If either prime power is 5, the minus-one supports already disagree. -/
def H1 : Prop :=
  ∀ p p' a b : ℕ, p.Prime → p'.Prime → p % 4 = 1 → p' % 4 = 1 →
    0 < a → 0 < b →
    let q := p ^ a
    let q' := p' ^ b
    p ∣ q' ^ 2 + 1 → p' ∣ q ^ 2 + 1 →
      (q = 5 ∨ q' = 5) →
      (q ^ 2 - 1).primeFactors ≠ (q' ^ 2 - 1).primeFactors

/-- In the remaining case, equality of the minus-one supports must force
inequality of the augmented plus-one supports. -/
def H2 : Prop :=
  ∀ p p' a b : ℕ, p.Prime → p'.Prime → p % 4 = 1 → p' % 4 = 1 →
    0 < a → 0 < b →
    let q := p ^ a
    let q' := p' ^ b
    p ∣ q' ^ 2 + 1 → p' ∣ q ^ 2 + 1 →
      q ≠ 5 → q' ≠ 5 →
      (q ^ 2 - 1).primeFactors = (q' ^ 2 - 1).primeFactors →
      insert p (q ^ 2 + 1).primeFactors ≠ insert p' (q' ^ 2 + 1).primeFactors

lemma five_minus_support_ne {r b : ℕ} (hr : r.Prime) (hm : r % 4 = 1)
    (hb : 0 < b) (hd : r ∣ (5 : ℕ) ^ 2 + 1) :
    ((5 : ℕ) ^ 2 - 1).primeFactors ≠ ((r ^ b) ^ 2 - 1).primeFactors := by
  change r ∣ 2 * 13 at hd
  have he : r = 13 := by
    rcases hr.dvd_mul.mp hd with h | h
    · have htwo := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      subst r
      norm_num at hm
    · exact (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp h
  subst r
  have hdiv : 7 ∣ ((13 : ℕ) ^ b) ^ 2 - 1 := by
    rw [← pow_mul]
    exact dvd_trans (show 7 ∣ (13 : ℕ) ^ 2 - 1 by decide)
      (Nat.pow_sub_one_dvd_pow_sub_one 13 (dvd_mul_left 2 b))
  have hlarge : 13 ≤ ((13 : ℕ) ^ b) ^ 2 := by
    rw [← pow_mul]
    exact le_self_pow₀ (by decide) (by omega)
  have hmem : 7 ∈ (((13 : ℕ) ^ b) ^ 2 - 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, hdiv, by omega⟩
  intro heq
  rw [← heq] at hmem
  exact (by decide : ¬ (7 : ℕ) ∣ 5 ^ 2 - 1) (Nat.dvd_of_mem_primeFactors hmem)

theorem H1_proved : H1 := by
  intro p p' a b hp hp' hm hm' ha hb q q' hdiv hdiv' hfive
  change p ^ a = 5 ∨ p' ^ b = 5 at hfive
  rcases hfive with h | h
  · change p' ∣ (p ^ a) ^ 2 + 1 at hdiv'
    change ((p ^ a) ^ 2 - 1).primeFactors ≠ ((p' ^ b) ^ 2 - 1).primeFactors
    rw [h] at hdiv' ⊢
    exact five_minus_support_ne hp' hm' hb hdiv'
  · change p ∣ (p' ^ b) ^ 2 + 1 at hdiv
    change ((p ^ a) ^ 2 - 1).primeFactors ≠ ((p' ^ b) ^ 2 - 1).primeFactors
    rw [h] at hdiv ⊢
    exact Ne.symm (five_minus_support_ne hp hm ha hdiv)

theorem main : H1 → H2 → type_of% @OMA.S_mo_141953.main := by
  intro h₁ h₂ p p' a b hp hp' hm hm' ha hb q q' hdiv hdiv' hsets
  by_cases hfive : p ^ a = 5 ∨ p' ^ b = 5
  · exact h₁ p p' a b hp hp' hm hm' ha hb hdiv hdiv' hfive hsets.1
  · have hq : p ^ a ≠ 5 := fun h => hfive (Or.inl h)
    have hq' : p' ^ b ≠ 5 := fun h => hfive (Or.inr h)
    exact h₂ p p' a b hp hp' hm hm' ha hb hdiv hdiv' hq hq' hsets.1 hsets.2

end OMA.R_mo_141953_R2
