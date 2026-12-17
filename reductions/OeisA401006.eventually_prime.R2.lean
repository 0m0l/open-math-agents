import FormalConjectures.OEIS.«401006»

namespace OMA.R_OeisA401006_eventually_prime_R2

open OeisA401006

private theorem prepend {n m t : ℕ} (h : (a^[t]) n = m)
    (hm : ReachesPrime m) : ReachesPrime n := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + t, by rwa [Function.iterate_add_apply, h]⟩

private theorem odd_next {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (h₂ : n.maxPrimeFac ≠ 2) : a n % 2 = 1 := by
  have hp := Nat.prime_maxPrimeFac_of_one_lt n hn
  have hpOdd : n.maxPrimeFac % 2 = 1 := hp.eq_two_or_odd.resolve_left h₂
  have hdigits : 0 < decimalDigitCount n.maxPrimeFac := by
    have hlt : n.maxPrimeFac < 10 ^ decimalDigitCount n.maxPrimeFac := by
      simpa [decimalDigitCount, hp.ne_zero] using
        (Nat.lt_base_pow_length_digits (b := 10) (m := n.maxPrimeFac) (by decide))
    by_contra! h
    have hz : decimalDigitCount n.maxPrimeFac = 0 := by omega
    rw [hz, pow_zero] at hlt
    exact (not_lt_of_ge hp.one_lt.le) hlt
  have hpow : 10 ^ decimalDigitCount n.maxPrimeFac % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdigits.ne'
    rw [hk, pow_succ]
    omega
  simp [a, not_le.mpr hn, hc, decimalAppend, Nat.add_mod, Nat.mul_mod, hpow, hpOdd]

private theorem odd_second {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (h₂ : n.maxPrimeFac = 2) : ∃ c : ℕ, a n = 2 * c ∧ 1 < c ∧ c % 2 = 1 := by
  have hd : 2 ∣ n := by
    rw [← h₂]
    exact Nat.maxPrimeFac_dvd
  have heq : n = 2 * (n / 2) := (Nat.mul_div_cancel' hd).symm
  have hn₂ : n ≠ 2 := fun h => hc (h ▸ Nat.prime_two)
  have hhalf : 1 < n / 2 := by omega
  have hhalfMax : (n / 2).maxPrimeFac ≤ 2 := by
    have hmax : n.maxPrimeFac = max 2 (n / 2).maxPrimeFac := by
      conv_lhs => rw [heq]
      rw [Nat.maxPrimeFac_mul (by decide) (by omega), Nat.prime_two.maxPrimeFac_eq_self]
    rw [h₂] at hmax
    calc
      (n / 2).maxPrimeFac ≤ max 2 (n / 2).maxPrimeFac := le_max_right _ _
      _ = 2 := hmax.symm
  have hp := Nat.prime_maxPrimeFac_of_one_lt (n / 2) hhalf
  have hp₁ := hp.one_lt
  have hhalfTwo : (n / 2).maxPrimeFac = 2 := by omega
  have hhalfDvd : 2 ∣ n / 2 := by
    simpa only [hhalfTwo] using (Nat.maxPrimeFac_dvd (n := n / 2))
  have hhalfEven := Nat.mod_eq_zero_of_dvd hhalfDvd
  refine ⟨5 * (n / 2) + 1, ?_, by omega, by omega⟩
  have hdigits : decimalDigitCount 2 = 1 := by decide
  simp [a, not_le.mpr hn, hc, h₂, decimalAppend, hdigits]
  omega

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 1 → ∃ t : ℕ,
    ((a^[t]) n).Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) n = p * q

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p ≤ q → ∃ t : ℕ,
    ((a^[t]) (p * q)).Prime ∨ ∃ r s : ℕ,
      r.Prime ∧ s.Prime ∧ 2 < r ∧ r ≤ s ∧ r < p ∧ (a^[t]) (p * q) = r * s

theorem main : H1 → H2 → type_of% @OeisA401006.eventually_prime := by
  intro hStart hStep
  have hSemi : ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p ≤ q →
      ReachesPrime (p * q) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hp hq hp₂ hpq
      obtain ⟨t, hprime | ⟨r, s, hr, hs, hr₂, hrs, hrp, ht⟩⟩ := hStep p q hp hq hp₂ hpq
      · exact ⟨t, hprime⟩
      · exact prepend ht (ih r hrp s hr hs hr₂ hrs)
  have hOdd : ∀ n : ℕ, 2 ≤ n → n % 2 = 1 → ReachesPrime n := by
    intro n hn hodd
    obtain ⟨t, hp | ⟨p, q, hp, hq, hp₂, hpq, ht⟩⟩ := hStart n hn hodd
    · exact ⟨t, hp⟩
    · exact prepend ht (hSemi p q hp hq hp₂ hpq)
  intro n hn
  by_cases hp : n.Prime
  · exact ⟨0, hp⟩
  have hlt := lt_a_of_not_prime (by omega : 1 < n) hp
  by_cases h₂ : n.maxPrimeFac = 2
  · obtain ⟨c, hc, hc₁, hcOdd⟩ := odd_second (by omega : 1 < n) hp h₂
    have hnextNonprime : ¬ (a n).Prime := by
      rw [hc, Nat.prime_mul_iff]
      omega
    have hnextFactor : (a n).maxPrimeFac ≠ 2 := by
      have hcp := Nat.prime_maxPrimeFac_of_one_lt c hc₁
      have hcp₁ := hcp.one_lt
      have hc₂ : c.maxPrimeFac ≠ 2 := by
        intro heq
        have hd : 2 ∣ c := by
          rw [← heq]
          exact Nat.maxPrimeFac_dvd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      rw [hc, Nat.maxPrimeFac_mul (by decide) (by omega), Nat.prime_two.maxPrimeFac_eq_self,
        max_eq_right (by omega : 2 ≤ c.maxPrimeFac)]
      exact hc₂
    have hodd := odd_next (by omega : 1 < a n) hnextNonprime hnextFactor
    have hnextLt := lt_a_of_not_prime (by omega : 1 < a n) hnextNonprime
    exact prepend (t := 2) rfl (hOdd (a (a n)) (by omega) hodd)
  · exact prepend (t := 1) rfl (hOdd (a n) (by omega) (odd_next (by omega) hp h₂))

end OMA.R_OeisA401006_eventually_prime_R2
